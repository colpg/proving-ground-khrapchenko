import Khrapchenko.Statements

open Khrapchenko

theorem Khrapchenko.mem_inputs : Khrapchenko.mem_inputs.Statement := by
  intro n
  induction n with
  | zero =>
    intro x
    cases x <;> simp [inputs]
  | succ n ih =>
    intro x
    cases x with
    | nil => simp [inputs]
    | cons b bs =>
      cases b <;> simp [inputs, ih]
