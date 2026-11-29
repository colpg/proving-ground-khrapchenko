import Khrapchenko.Statements

open Khrapchenko

theorem Khrapchenko.nodup_inputs : Khrapchenko.nodup_inputs.Statement := by
  intro n
  induction n with
  | zero => simp [inputs]
  | succ n ih =>
    change List.Pairwise (· ≠ ·) _ at ih ⊢
    simpa [inputs, List.pairwise_append, List.pairwise_map] using And.intro ih ih
