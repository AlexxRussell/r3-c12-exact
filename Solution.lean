module

public import CycleProofs

@[expose] public section

namespace ThreeColourCycles

theorem twelve_cycle_ramsey :
    IsLeast
      {m : ℕ | ∀ (f : Fin m → Fin m → Fin 3), (∀ u v, f u v = f v u) →
        ∃ (emb : Fin 12 → Fin m), Function.Injective emb ∧
          ∃ col : Fin 3, ∀ a b : Fin 12,
            ((a.val + 1) % 12 = b.val ∨ (b.val + 1) % 12 = a.val) →
            f (emb a) (emb b) = col} 24 := by
  exact RefereeR3C12.referee_erdos_555_r3_c12_isLeast_24

end ThreeColourCycles

namespace ThreeColourCycles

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
  exact RefereeR3C12.referee_strict_raw_r3_c12_eq_24

end ThreeColourCycles

#print axioms ThreeColourCycles.twelve_cycle_ramsey
#print axioms ThreeColourCycles.sharp_bounds
