import Khrapchenko.Statements

open Khrapchenko

theorem Khrapchenko.get_flip_other : Khrapchenko.get_flip_other.Statement := by
  intro i j x
  induction x generalizing i j with
  | nil => simp [flip]
  | cons b bs ih =>
    intro h
    cases i with
    | zero =>
      cases j with
      | zero => exact (h rfl).elim
      | succ j => rfl
    | succ i =>
      cases j with
      | zero => rfl
      | succ j => exact ih i j (fun e => h (congrArg Nat.succ e))
