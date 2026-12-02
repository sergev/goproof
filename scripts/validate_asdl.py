#!/usr/bin/env python3
#
# Validate ASDL file. Requires the Python package pyasdl.
# Adopted from vcc/scripts/validate_asdl.py.
#
import sys

if len(sys.argv) != 2:
    print("Usage: validate_asdl.py file.asdl")
    sys.exit(2)
file_path = sys.argv[1]

import pyasdl

# Types that need no definition.
BUILTIN_TYPES = {"identifier", "string", "int", "bool", "constant", "bytes", "object",
                 "bigint", "rune", "Pos"}

def strip_asdl_comments(text):
    # pyasdl accepts # comments; also allow -- comments of standard ASDL.
    lines = []
    for line in text.splitlines():
        idx = line.find('--')
        if idx >= 0:
            line = line[:idx]
        lines.append(line)
    return '\n'.join(lines)

def describe(type_def):
    value = type_def.value
    if isinstance(value, pyasdl.Sum):
        return f"sum of {len(value.types)} constructors"
    return f"product of {len(value.fields)} fields"

def check(schema):
    """Return a list of error messages."""
    errors = []
    type_names = set()
    # Each type and constructor name must be unique, so that it maps to
    # one type in generated code.
    defined = {}
    def define(name, what):
        if name in defined:
            errors.append(f"{what} '{name}' redefines {defined[name]} '{name}'")
        else:
            defined[name] = what

    for type_def in schema.body:
        define(type_def.name, "type")
        type_names.add(type_def.name)

    def check_fields(owner, fields):
        seen = set()
        for field in fields:
            if field.kind not in type_names and field.kind not in BUILTIN_TYPES:
                errors.append(f"'{owner}' references undefined type '{field.kind}'")
            if field.name is not None:
                if field.name in seen:
                    errors.append(f"'{owner}' has duplicate field '{field.name}'")
                seen.add(field.name)

    used = set()
    for type_def in schema.body:
        value = type_def.value
        if isinstance(value, pyasdl.Sum):
            for ctor in value.types:
                if ctor.name != type_def.name:
                    define(ctor.name, "constructor")
                check_fields(f"{type_def.name}.{ctor.name}", list(ctor.fields or []) + list(value.attributes or []))
                used.update(f.kind for f in ctor.fields or [])
        else:
            check_fields(type_def.name, list(value.fields) + list(value.attributes or []))
            used.update(f.kind for f in value.fields)
        used.update(f.kind for f in value.attributes or [])

    # Every type but the first (the root) should be used.
    for type_def in schema.body[1:]:
        if type_def.name not in used:
            errors.append(f"type '{type_def.name}' is never used")
    return errors

def validate_asdl_file(file_path):
    try:
        with open(file_path, 'r') as f:
            asdl_content = f.read()

        asdl_content = strip_asdl_comments(asdl_content)
        schema = pyasdl.parse(asdl_content)
        if not schema or not schema.body:
            print("Error: No type definitions found in schema.")
            return False

        print("ASDL file parsed successfully!")
        print(f"\nModule Name: {schema.name}")
        print("Defined Types:")
        for type_def in schema.body:
            print(f" - {type_def.name}: {describe(type_def)}")

        errors = check(schema)
        if errors:
            print("\nValidation Errors:")
            for e in errors:
                print(f"  {e}")
            return False
        print("\nValidation Passed: all types defined, names unique, all types used.")
        return True

    except SyntaxError as e:
        print(f"Syntax Error in ASDL file: {e}")
        return False
    except FileNotFoundError:
        print(f"Error: File '{file_path}' not found.")
        return False

print(f"Validating ASDL file: {file_path}")
is_valid = validate_asdl_file(file_path)
print(f"\nValidation Result: {'Valid' if is_valid else 'Invalid'}")
sys.exit(0 if is_valid else 1)
