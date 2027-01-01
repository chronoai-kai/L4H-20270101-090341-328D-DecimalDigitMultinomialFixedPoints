import SevenCarry

namespace DigitCompression

private def zeros (digits : List ℕ) : ℕ := digits.count 0

private theorem digit_factorial_bound (d : ℕ) (hd : d < 10) :
    10 * d.factorial ≤ 4 ^ d * 2 ^ digitGap d *
      10 ^ (d.factorial.factorization 5 + if d = 0 then 1 else 0) := by
  have table : ∀ a : Fin 10, 10 * a.val.factorial ≤ 4 ^ a.val * 2 ^ digitGap a.val *
      10 ^ (a.val.factorial.factorization 5 + if a.val = 0 then 1 else 0) := by
    decide +kernel
  exact table ⟨d, hd⟩

private theorem list_factorial_bound (ds : List ℕ) (small : ∀ d ∈ ds, d < 10) :
    10 ^ ds.length * denom ds ≤ 4 ^ ds.sum * 2 ^ (ds.map digitGap).sum *
      10 ^ ((denom ds).factorization 5 + zeros ds) := by
  induction ds with
  | nil => decide +kernel
  | cons d ds ih =>
    have hd := digit_factorial_bound d (small _ List.mem_cons_self)
    have hs := ih (fun a ha => small a (List.mem_cons_of_mem _ ha))
    have hf := Nat.factorization_mul (Nat.factorial_ne_zero d) (denom_pos ds).ne'
    change 10 ^ (ds.length + 1) * (d.factorial * denom ds) ≤
      4 ^ (d + ds.sum) * 2 ^ (digitGap d + (ds.map digitGap).sum) *
        10 ^ ((d.factorial * denom ds).factorization 5 + zeros (d :: ds))
    rw [hf, Finsupp.add_apply]
    have hz : zeros (d :: ds) = zeros ds + (if d = 0 then 1 else 0) := by
      by_cases e : d = 0 <;> simp [zeros, e]
    rw [hz, show d.factorial.factorization 5 + (denom ds).factorization 5 +
        (zeros ds + if d = 0 then 1 else 0) =
        (d.factorial.factorization 5 + if d = 0 then 1 else 0) +
          ((denom ds).factorization 5 + zeros ds) by omega]
    simp only [pow_add, pow_one]
    convert Nat.mul_le_mul hd hs using 1 <;> ring

private theorem binary_sum_bound (s : ℕ) (hs : 251 ≤ s) :
    24 * (Nat.digits 2 s).sum ≤ s := by
  by_cases hsmall : s < 256
  · have test : ∀ i : Fin 5, 24 * (Nat.digits 2 (251+i.val)).sum ≤ 251+i.val := by
      decide +kernel
    have ht := test ⟨s-251, by omega⟩
    simpa only [Nat.add_sub_of_le hs] using ht
  · let k := Nat.log 2 s
    have spos : s ≠ 0 := by omega
    have hk : 8 ≤ k := (Nat.le_log_iff_pow_le (by decide) spos).2 (by norm_num; omega)
    have hpow : ∀ k : ℕ, 8 ≤ k → 24 * (k+1) ≤ 2^k := by
      intro k bound
      induction k, bound using Nat.le_induction with
      | base => decide
      | succ q hq ih =>
        rw [pow_succ]
        omega
    have hsum : (Nat.digits 2 s).sum ≤ (Nat.digits 2 s).length := by
      simpa using List.sum_le_length_nsmul (Nat.digits 2 s) 1 (fun d hd => by
        have := Nat.digits_lt_base (by decide : 1 < (2 : ℕ)) hd
        omega)
    rw [Nat.length_digits 2 s (by decide) spos] at hsum
    exact (Nat.mul_le_mul_left _ hsum).trans ((hpow k hk).trans (Nat.pow_log_le_self 2 spos))

set_option exponentiation.threshold 10000 in
set_option maxRecDepth 12000 in
private theorem factorial_growth (s : ℕ) (hs : 251 ≤ s) :
    10 ^ (12 * 268) * (4 ^ 12 * 2 ^ 2 * 10 ^ 3) ^ s ≤ s.factorial ^ 12 := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s h ih =>
    have step : 4 ^ 12 * 2 ^ 2 * 10 ^ 3 ≤ (s+1)^12 := by
      exact (show 4 ^ 12 * 2 ^ 2 * 10 ^ 3 ≤ (252:ℕ)^12 by decide).trans
        (Nat.pow_le_pow_left (by omega) 12)
    calc
      10 ^ (12 * 268) * (4 ^ 12 * 2 ^ 2 * 10 ^ 3) ^ (s+1) =
          (10 ^ (12 * 268) * (4 ^ 12 * 2 ^ 2 * 10 ^ 3) ^ s) *
            (4 ^ 12 * 2 ^ 2 * 10 ^ 3) := by
              rw [pow_succ _ s]
              exact (mul_assoc _ _ _).symm
      _ ≤ s.factorial ^ 12 * (s+1)^12 := Nat.mul_le_mul ih step
      _ = (s+1).factorial ^ 12 := by
        rw [← mul_pow, Nat.mul_comm s.factorial, ← Nat.factorial_succ]

/-- In the small two-adic branch with large digit sum, at least 269 zero
digits remain after removing any number of actual trailing zeros. -/
theorem zeros_above_268_in_small_two_adic_branch (n t : ℕ) (nonzero : n ≠ 0)
    (fixed : digitCoefficient n = n) (adics : n.factorization 2 ≤ n.factorization 5)
    (trailing : 10 ^ t ∣ n) (large : 251 ≤ (Nat.digits 10 n).sum) :
    t + 268 < (Nat.digits 10 n).count 0 := by
  let ds := Nat.digits 10 n
  let s := ds.sum
  let u₀ := (ds.map digitGap).sum
  let d₅ := (denom ds).factorization 5
  let z := zeros ds
  have small : ∀ d ∈ ds, d < 10 := fun _ hd => Nat.digits_lt_base (by decide) hd
  have mul_eq : n * denom ds = s.factorial := by
    have hh := quotient_mul ds
    change ds.multinomial = n at fixed
    rwa [fixed] at hh
  have hgap : 6 * u₀ ≤ s := by
    have hcmp := frozen_compression n 0 (by simpa [fixed] using adics)
    dsimp only at hcmp
    have hsbin := binary_sum_bound s large
    have hu := digitGap_sum ds small
    change (u₀ : ℤ) = u ds at hu
    have hub : u ds ≤ 4 * ((Nat.digits 2 s).sum : ℤ) := by
      change _ ∧ u ds ≤ 4 * ((Nat.digits 2 s).sum : ℤ) -
        ((Nat.digits 5 s).sum : ℤ) + 4 * 0 ∧ _ at hcmp
      omega
    omega
  have hfive : 4 * (t + d₅) ≤ s := by
    have hp : Nat.Prime 5 := by decide
    have h5 : 5 ^ t ∣ n := (pow_dvd_pow_of_dvd (by decide : (5 : ℕ) ∣ 10) t).trans trailing
    have hval := (hp.pow_dvd_iff_le_factorization nonzero).1 h5
    have hf := legendre 5 hp s
    have hbalance := factorization_balance ds 5
    have fixed' : ds.multinomial = n := fixed
    rw [fixed'] at hbalance
    change (n.factorization 5 : ℤ) + (d₅ : ℤ) = (s.factorial.factorization 5 : ℤ) at hbalance
    omega
  have strict : s.factorial < 4 ^ s * 2 ^ u₀ * 10 ^ (d₅ + z) := by
    rw [← mul_eq]
    exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_base_pow_length_digits (by decide : 1 < (10:ℕ)))
      (denom_pos ds)).trans_le (list_factorial_bound ds small)
  by_contra fail
  have hz : z ≤ t + 268 := by change ¬ t + 268 < z at fail; omega
  have largepow := factorial_growth s large
  have smallerpow := (pow_lt_pow_iff_left₀ (by positivity : 0 ≤ s.factorial)
    (by positivity : 0 ≤ 4 ^ s * 2 ^ u₀ * 10 ^ (d₅ + z)) (by decide : (12 : ℕ) ≠ 0)).2 strict
  have hle : (4 ^ s * 2 ^ u₀ * 10 ^ (d₅ + z)) ^ 12 ≤
      10 ^ (12 * 268) * (4 ^ 12 * 2 ^ 2 * 10 ^ 3) ^ s := by
    simp only [mul_pow, ← pow_mul]
    have e₁ : s*12=12*s := by omega
    have e₂ : u₀*12≤2*s := by omega
    have e₃ : (d₅+z)*12≤3*s+12*268 := by omega
    rw [e₁]
    have h := Nat.mul_le_mul
      (Nat.mul_le_mul_left ((4:ℕ)^(12*s)) (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) e₂))
      (Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) e₃)
    simpa only [pow_add, mul_assoc, mul_left_comm, mul_comm] using h
  exact (not_lt_of_ge (hle.trans largepow)) smallerpow

end DigitCompression

#print axioms DigitCompression.zeros_above_268_in_small_two_adic_branch
