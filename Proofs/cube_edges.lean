import Khrapchenko.Statements
import Proofs.edges_ge
import Proofs.neighbours

open Khrapchenko

theorem Khrapchenko.cube_edges : Khrapchenko.cube_edges.Statement := by
  intro n p
  exact edges_ge n (cls n p) (cls n (!p)) (neighbours n p)
