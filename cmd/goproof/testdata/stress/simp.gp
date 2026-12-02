package stress

func f0(x Nat) Nat { x }

func f1(x Nat) Nat { f0(x) }
func f2(x Nat) Nat { f1(x) }
func f3(x Nat) Nat { f2(x) }
func f4(x Nat) Nat { f3(x) }
func f5(x Nat) Nat { f4(x) }
func f6(x Nat) Nat { f5(x) }
func f7(x Nat) Nat { f6(x) }
func f8(x Nat) Nat { f7(x) }
func f9(x Nat) Nat { f8(x) }
func f10(x Nat) Nat { f9(x) }
func f11(x Nat) Nat { f10(x) }
func f12(x Nat) Nat { f11(x) }
func f13(x Nat) Nat { f12(x) }
func f14(x Nat) Nat { f13(x) }
func f15(x Nat) Nat { f14(x) }
func f16(x Nat) Nat { f15(x) }
func f17(x Nat) Nat { f16(x) }
func f18(x Nat) Nat { f17(x) }
func f19(x Nat) Nat { f18(x) }
func f20(x Nat) Nat { f19(x) }
func f21(x Nat) Nat { f20(x) }
func f22(x Nat) Nat { f21(x) }
func f23(x Nat) Nat { f22(x) }
func f24(x Nat) Nat { f23(x) }
func f25(x Nat) Nat { f24(x) }
func f26(x Nat) Nat { f25(x) }
func f27(x Nat) Nat { f26(x) }
func f28(x Nat) Nat { f27(x) }
func f29(x Nat) Nat { f28(x) }
func f30(x Nat) Nat { f29(x) }
func f31(x Nat) Nat { f30(x) }
func f32(x Nat) Nat { f31(x) }
func f33(x Nat) Nat { f32(x) }
func f34(x Nat) Nat { f33(x) }
func f35(x Nat) Nat { f34(x) }
func f36(x Nat) Nat { f35(x) }
func f37(x Nat) Nat { f36(x) }
func f38(x Nat) Nat { f37(x) }
func f39(x Nat) Nat { f38(x) }
func f40(x Nat) Nat { f39(x) }

@simp
theorem F1(x Nat) f1(x) == f0(x) { rfl }

@simp
theorem F2(x Nat) f2(x) == f1(x) { rfl }

@simp
theorem F3(x Nat) f3(x) == f2(x) { rfl }

@simp
theorem F4(x Nat) f4(x) == f3(x) { rfl }

@simp
theorem F5(x Nat) f5(x) == f4(x) { rfl }

@simp
theorem F6(x Nat) f6(x) == f5(x) { rfl }

@simp
theorem F7(x Nat) f7(x) == f6(x) { rfl }

@simp
theorem F8(x Nat) f8(x) == f7(x) { rfl }

@simp
theorem F9(x Nat) f9(x) == f8(x) { rfl }

@simp
theorem F10(x Nat) f10(x) == f9(x) { rfl }

@simp
theorem F11(x Nat) f11(x) == f10(x) { rfl }

@simp
theorem F12(x Nat) f12(x) == f11(x) { rfl }

@simp
theorem F13(x Nat) f13(x) == f12(x) { rfl }

@simp
theorem F14(x Nat) f14(x) == f13(x) { rfl }

@simp
theorem F15(x Nat) f15(x) == f14(x) { rfl }

@simp
theorem F16(x Nat) f16(x) == f15(x) { rfl }

@simp
theorem F17(x Nat) f17(x) == f16(x) { rfl }

@simp
theorem F18(x Nat) f18(x) == f17(x) { rfl }

@simp
theorem F19(x Nat) f19(x) == f18(x) { rfl }

@simp
theorem F20(x Nat) f20(x) == f19(x) { rfl }

@simp
theorem F21(x Nat) f21(x) == f20(x) { rfl }

@simp
theorem F22(x Nat) f22(x) == f21(x) { rfl }

@simp
theorem F23(x Nat) f23(x) == f22(x) { rfl }

@simp
theorem F24(x Nat) f24(x) == f23(x) { rfl }

@simp
theorem F25(x Nat) f25(x) == f24(x) { rfl }

@simp
theorem F26(x Nat) f26(x) == f25(x) { rfl }

@simp
theorem F27(x Nat) f27(x) == f26(x) { rfl }

@simp
theorem F28(x Nat) f28(x) == f27(x) { rfl }

@simp
theorem F29(x Nat) f29(x) == f28(x) { rfl }

@simp
theorem F30(x Nat) f30(x) == f29(x) { rfl }

@simp
theorem F31(x Nat) f31(x) == f30(x) { rfl }

@simp
theorem F32(x Nat) f32(x) == f31(x) { rfl }

@simp
theorem F33(x Nat) f33(x) == f32(x) { rfl }

@simp
theorem F34(x Nat) f34(x) == f33(x) { rfl }

@simp
theorem F35(x Nat) f35(x) == f34(x) { rfl }

@simp
theorem F36(x Nat) f36(x) == f35(x) { rfl }

@simp
theorem F37(x Nat) f37(x) == f36(x) { rfl }

@simp
theorem F38(x Nat) f38(x) == f37(x) { rfl }

@simp
theorem F39(x Nat) f39(x) == f38(x) { rfl }

@simp
theorem F40(x Nat) f40(x) == f39(x) { rfl }

@simp
theorem F0(x Nat) f0(x) == x { rfl }

theorem SimpChain(a, b Nat) f40(a) + f40(b) == f40(b) + f40(a) {
	simp
	exact Nat.AddComm(a, b)
}
