import Khrapchenko.Statements
import Proofs.adj_symm
import Proofs.adjb_iff
import Proofs.edges_cons_right

open Khrapchenko

theorem Khrapchenko.edges_symm : Khrapchenko.edges_symm.Statement := by
  intro A B
  have comm (a b : List Bool) : adjb a b = adjb b a := by
    apply Bool.eq_iff_iff.mpr
    rw [adjb_iff, adjb_iff]
    exact ⟨adj_symm a b, adj_symm b a⟩
  induction A with
  | nil =>
    induction B with
    | nil => rfl
    | cons b bs ih => simpa [edges] using ih
  | cons a as ih =>
    rw [edges, edges_cons_right, ih]
    have e : adjb a = (fun b => adjb b a) := funext (comm a)
    rw [e]
