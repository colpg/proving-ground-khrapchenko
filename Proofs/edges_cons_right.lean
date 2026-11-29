import Khrapchenko.Statements

open Khrapchenko

theorem Khrapchenko.edges_cons_right : Khrapchenko.edges_cons_right.Statement := by
  intro A b B
  induction A with
  | nil => simp [edges]
  | cons a as ih =>
    cases h : adjb a b <;> simp [edges, ih, h] <;> omega
