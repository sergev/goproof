#!/bin/sh
# Warn, as a GitHub annotation, of each benchmark of a benchstat
# comparison that got worse by more than a threshold, in percent.
# Usage: bench_regressions.sh threshold bench-diff.txt
threshold=$1
awk -v t="$threshold" '
	# The second line of a section header names its unit:
	# "│ sec/op │ sec/op vs base │".
	/│/ && /vs base/ { unit = $2; next }
	{
		for (i = 1; i <= NF; i++)
			if ($i ~ /^\+[0-9.]+%$/ && substr($i, 2) + 0 > t) {
				printf "::warning::%s %s %s\n", $1, unit, $i
				found = 1
			}
	}
	END { if (!found) print "No regression above " t "%." }
' "$2"
