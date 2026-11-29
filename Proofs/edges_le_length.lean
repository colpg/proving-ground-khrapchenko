import Khrapchenko.Statements
import Proofs.adjb_iff
import Proofs.count_le_one

open Khrapchenko

theorem Khrapchenko.edges_le_length : Khrapchenko.edges_le_length.Statement := by
  intro A B distinct
  induction A with
  | nil => simp [edges]
  | cons a rest ih =>
    intro unique
    have atHead : B.countP (adjb a) ≤ 1 := by
      apply count_le_one _ B distinct
      intro b hb c hc pb pc
      exact unique a (by simp) b hb c hc ((adjb_iff a b).mp pb) ((adjb_iff a c).mp pc)
    have inTail : edges rest B ≤ rest.length := by
      apply ih
      intro x hx
      exact unique x (List.mem_cons_of_mem a hx)
    simp only [edges, List.length_cons]
    omega
