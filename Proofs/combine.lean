import Khrapchenko.Statements
import Proofs.four_mul_le

open Khrapchenko

theorem Khrapchenko.combine : Khrapchenko.combine.Statement := by
  intro h k l m a c b hh hk
  have prod := Nat.mul_le_mul_left 4 (Nat.mul_le_mul hh hk)
  have am := four_mul_le (l*c*b) (m*a*b)
  have cross : 2*h*k ≤ l*c*b + m*a*b := by
    apply Nat.mul_self_le_mul_self_iff.mp
    calc
      (2*h*k)*(2*h*k) = 4*((h*h)*(k*k)) := by grind
      _ ≤ 4*((l*a*b)*(m*c*b)) := prod
      _ = 4*((l*c*b)*(m*a*b)) := by ac_rfl
      _ ≤ _ := am
  grind
