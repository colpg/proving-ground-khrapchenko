import Khrapchenko.Statements
import Proofs.get_flip_other
import Proofs.get_flip_self

open Khrapchenko

theorem Khrapchenko.flips_nodup : Khrapchenko.flips_nodup.Statement := by
  intro x
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro i j hi _ hij heq
  have hread := congrArg (fun y : List Bool => y.getD i false) heq
  change (flip i x).getD i false = (flip j x).getD i false at hread
  rw [get_flip_self i x (List.mem_range.mp hi), get_flip_other j i x (Ne.symm hij)] at hread
  simp at hread
