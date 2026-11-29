import Khrapchenko.Statements
open Khrapchenko

theorem Khrapchenko.flip_flip : Khrapchenko.flip_flip.Statement := by
  intro i x
  induction x generalizing i with
  | nil => simp [flip]
  | cons b bs ih =>
    cases i with
    | zero => simp [flip]
    | succ i => simp [flip, ih]
