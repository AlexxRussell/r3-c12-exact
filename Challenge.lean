module

public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace ThreeColourCycles

/-- The least order forcing a monochromatic twelve-cycle in every symmetric three-colouring is 24. -/
theorem twelve_cycle_ramsey :
    IsLeast
      {m : ℕ | ∀ (f : Fin m → Fin m → Fin 3), (∀ u v, f u v = f v u) →
        ∃ (emb : Fin 12 → Fin m), Function.Injective emb ∧
          ∃ col : Fin 3, ∀ a b : Fin 12,
            ((a.val + 1) % 12 = b.val ∨ (b.val + 1) % 12 = a.val) →
            f (emb a) (emb b) = col} 24 := by
  sorry

end ThreeColourCycles

namespace ThreeColourCycles

/-- There is an avoiding colouring on 23 vertices, and every colouring on 24 has an injective cycle with one colour on all twelve edges, including the closing edge. -/
theorem sharp_bounds :
    (∃ f : Fin 23 → Fin 23 → Fin 3,
      (∀ u v : Fin 23, f u v = f v u) ∧
      ¬ ∃ (col : Fin 3) (v : Fin 12 → Fin 23),
        Function.Injective v ∧
        ∀ i : Fin 12,
          f (v i) (v ⟨(i.val + 1) % 12, Nat.mod_lt _ (by decide)⟩) = col) ∧
    (∀ f : Fin 24 → Fin 24 → Fin 3,
      (∀ u v : Fin 24, f u v = f v u) →
      ∃ (col : Fin 3) (v : Fin 12 → Fin 24),
        Function.Injective v ∧
        ∀ i : Fin 12,
          f (v i) (v ⟨(i.val + 1) % 12, Nat.mod_lt _ (by decide)⟩) = col) := by
  sorry

end ThreeColourCycles
