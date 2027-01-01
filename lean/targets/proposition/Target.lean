import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Choose.Multinomial

def digitCoefficient (n : Nat) : Nat :=
  (Nat.digits 10 n).multinomial

def wishpool_target_prop : Prop :=
  ∀ n : Nat, digitCoefficient n = n ↔ n = 1 ∨ n = 1512
