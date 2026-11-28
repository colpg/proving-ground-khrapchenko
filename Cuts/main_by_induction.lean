import Khrapchenko.Statements
open Khrapchenko

theorem Khrapchenko.main_by_induction (h1 : Khrapchenko.leaf.Statement) (h2 : Khrapchenko.and_step.Statement)
    (h3 : Khrapchenko.or_step.Statement) : Khrapchenko.main.Statement := by
  intro F
  induction F with
  | var i negated => exact h1 i negated
  | and f g ihf ihg => exact h2 f g ihf ihg
  | or f g ihf ihg => exact h3 f g ihf ihg
