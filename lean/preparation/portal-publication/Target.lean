import Mathlib

def wishpool_target_prop : Prop :=
  let Coloring (n : ℕ) := { color : Fin n → Fin n → Fin 3 // ∀ x y, color x y = color y x }
  let hasStar (b n : ℕ) (coloring : Coloring n) : Prop :=
    ∃ (x : Fin n) (c : Fin 3),
      b + 1 ≤ (Finset.univ.filter fun y => y ≠ x ∧ coloring.val x y ≠ c).card
  let vertices (a b : ℕ) := Bool ⊕ (Fin a ⊕ Fin b)
  let hasDoubleStar (a b n : ℕ) (coloring : Coloring n) : Prop :=
    ∃ (c : Fin 3) (f : vertices a b ↪ Fin n),
      coloring.val (f (.inl false)) (f (.inl true)) ≠ c ∧
      (∀ i : Fin a, coloring.val (f (.inl false)) (f (.inr (.inl i))) ≠ c) ∧
      (∀ j : Fin b, coloring.val (f (.inl true)) (f (.inr (.inr j))) ≠ c)
  ∃ a b n : ℕ,
    1 ≤ a ∧ a ≤ b ∧ a + b + 2 ≤ n ∧
    (∃ coloring : Coloring (a + b + 1), ¬ hasStar b (a + b + 1) coloring) ∧
    (∀ coloring : Coloring n, hasStar b n coloring) ∧
    (∃ coloring : Coloring n, ¬ hasDoubleStar a b n coloring)
