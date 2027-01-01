import Target

theorem nonzero_digit_sum (ds : List Nat) : (ds.filter (· != 0)).sum = ds.sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
      by_cases h : d = 0
      · subst d
        simp [ih]
      · simp [h, ih]

theorem multinomial_filter_nonzero (ds : List Nat) :
    (ds.filter (· != 0)).multinomial = ds.multinomial := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
      by_cases h : d = 0
      · subst d
        simp [List.multinomial_cons, ih]
      · simp [h, List.multinomial_cons, ih]

theorem multinomial_permutation {ds es : List Nat} (h : ds.Perm es) :
    ds.multinomial = es.multinomial := by
  change (ds : Multiset Nat).multinomial = (es : Multiset Nat).multinomial
  exact congrArg Multiset.multinomial (Quot.sound h)

theorem digitCoefficient_eq_of_nonzero_digit_perm (n : Nat) (ds : List Nat)
    (h : ds.Perm ((Nat.digits 10 n).filter (· != 0))) :
    digitCoefficient n = ds.multinomial := by
  rw [digitCoefficient, multinomial_permutation h, multinomial_filter_nonzero]

example : digitCoefficient 0 = 1 := by decide +kernel
example : digitCoefficient 1 = 1 := by decide +kernel
example : digitCoefficient 1512 = 1512 := by decide +kernel
theorem fixed_point_multiset_mod_nine (n : Nat) (ds : List Nat)
    (h : ds.Perm ((Nat.digits 10 n).filter (· != 0)))
    (hf : digitCoefficient n = n) : Nat.ModEq 9 ds.multinomial ds.sum := by
  have hs : ds.sum = (Nat.digits 10 n).sum := h.sum_nat.trans (nonzero_digit_sum _)
  rw [← digitCoefficient_eq_of_nonzero_digit_perm n ds h, hf, hs]
  exact Nat.modEq_digits_sum 9 10 (by decide) n
