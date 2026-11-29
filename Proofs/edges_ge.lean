import Khrapchenko.Statements

open Khrapchenko

theorem Khrapchenko.edges_ge : Khrapchenko.edges_ge.Statement := by
  intro k A B
  induction A with
  | nil => simp [edges]
  | cons a as ih =>
    intro h
    have head := h a (List.mem_cons_self ..)
    have tail := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simpa [edges, Nat.mul_succ, Nat.add_comm] using Nat.add_le_add head tail
