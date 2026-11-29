import Cuts.bound_by_cube
import Proofs.main
import Proofs.cube_edges
import Proofs.cls_nonempty
import Proofs.nodup_inputs
import Proofs.mem_inputs
import Proofs.edges_symm
import Proofs.cancel
-- The closing proof of cut bound_by_cube: written from names, and judged like any other answer.

theorem Khrapchenko.bound : Khrapchenko.bound.Statement := Khrapchenko.bound_by_cube Khrapchenko.main Khrapchenko.cube_edges Khrapchenko.cls_nonempty Khrapchenko.nodup_inputs Khrapchenko.mem_inputs Khrapchenko.edges_symm Khrapchenko.cancel
