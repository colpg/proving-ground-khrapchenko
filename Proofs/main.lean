import Cuts.main_by_induction
import Proofs.leaf
import Proofs.and_step
import Proofs.or_step
-- The closing proof of cut main_by_induction: written from names, and judged like any other answer.

theorem Khrapchenko.main : Khrapchenko.main.Statement := Khrapchenko.main_by_induction Khrapchenko.leaf Khrapchenko.and_step Khrapchenko.or_step
