import AuditR3C12

/-!
# Independent Referee Audit: Unconditional `R_3(C_{12}) = 24`

Restates every headline theorem of `AuditR3C12` with ZERO `C1.*` symbols in the exported
theorem types (and ZERO `FormalConjecturesForMathlib.*` or `SimpleGraph.*` symbols in the
strict raw `Fin` theorems):

1. `referee_canonical_multicolourRamsey_c12_eq_24`:
   `SimpleGraph.multicolourRamsey (SimpleGraph.cycleGraph 12) 3 = 24`.
2. `referee_canonical_multicolourGraphRamsey_c12_eq_24`:
   `SimpleGraph.multicolourGraphRamsey 3 (SimpleGraph.cycleGraph 12) = 24`.
3. `referee_erdos_555_r3_c12_isLeast_24`:
   Exact `IsLeast` formulation on symmetric `Fin m → Fin m → Fin 3` colourings (`= 24`).
4. `referee_strict_raw_r3_c12_eq_24`:
   Completely definition-free raw `Fin 23` lower witness and `Fin 24` upper forcing
   with explicit modular step `(i.val + 1) % 12` (dropping redundant `v i ≠ v (i+1)`).
5. `referee_strict_raw_r3_c12_eq_24_add1`:
   Same definition-free exact statement using `Fin 12` cyclic addition `i + 1`.
-/

namespace RefereeR3C12

/-- 1. Canonical `FormalConjecturesForMathlib.multicolourRamsey`: `R_3(C_{12}) = 24`. -/
theorem referee_canonical_multicolourRamsey_c12_eq_24 :
    @SimpleGraph.multicolourRamsey (Fin 12) (@SimpleGraph.cycleGraph 12) 3 = 24 :=
  C1.r3_c12_eq_24

/-- 2. Canonical `FormalConjecturesForMathlib.multicolourGraphRamsey`: `R_3(C_{12}) = 24`. -/
theorem referee_canonical_multicolourGraphRamsey_c12_eq_24 :
    @SimpleGraph.multicolourGraphRamsey (Fin 12) _ 3 (@SimpleGraph.cycleGraph 12) = 24 :=
  C1.r3_c12_graphRamsey_eq_24

/-- 3. Definition-free `IsLeast` theorem (`FormalConjectures/ErdosProblems/555.lean`, `k=6, r=3`). -/
theorem referee_erdos_555_r3_c12_isLeast_24 :
    IsLeast
      {m : ℕ | ∀ (f : Fin m → Fin m → Fin 3), (∀ u v, f u v = f v u) →
        ∃ (emb : Fin 12 → Fin m), Function.Injective emb ∧
          ∃ col : Fin 3, ∀ a b : Fin 12,
            ((a.val + 1) % 12 = b.val ∨ (b.val + 1) % 12 = a.val) →
            f (emb a) (emb b) = col} 24 :=
  C1.erdos_555_r3_c12

/-- 4. Strictest definition-free raw `Fin 23` / `Fin 24` theorem (explicit modular step). -/
theorem referee_strict_raw_r3_c12_eq_24 :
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
  obtain ⟨⟨f23, hsym23, hno23⟩, h24⟩ := C1.raw_r3_c12_eq_24_mod
  refine ⟨⟨f23, hsym23, ?_⟩, fun f hsym => ?_⟩
  · rintro ⟨col, v, hinj, hadj⟩
    apply hno23
    refine ⟨col, v, hinj, fun i => ⟨?_, hadj i⟩⟩
    intro heq
    have hval := congrArg Fin.val (hinj heq)
    dsimp at hval
    have hi := i.isLt
    omega
  · obtain ⟨col, v, hinj, hadj⟩ := h24 f hsym
    exact ⟨col, v, hinj, fun i => (hadj i).2⟩

/-- 5. Strictest definition-free raw `Fin 23` / `Fin 24` theorem (`Fin 12` cyclic `i + 1`). -/
theorem referee_strict_raw_r3_c12_eq_24_add1 :
    (∃ f : Fin 23 → Fin 23 → Fin 3,
      (∀ u v : Fin 23, f u v = f v u) ∧
      ¬ ∃ (col : Fin 3) (v : Fin 12 → Fin 23),
        Function.Injective v ∧
        ∀ i : Fin 12, f (v i) (v (i + 1)) = col) ∧
    (∀ f : Fin 24 → Fin 24 → Fin 3,
      (∀ u v : Fin 24, f u v = f v u) →
      ∃ (col : Fin 3) (v : Fin 12 → Fin 24),
        Function.Injective v ∧
        ∀ i : Fin 12, f (v i) (v (i + 1)) = col) := by
  obtain ⟨⟨f23, hsym23, hno23⟩, h24⟩ := C1.raw_r3_c12_eq_24
  refine ⟨⟨f23, hsym23, ?_⟩, fun f hsym => ?_⟩
  · rintro ⟨col, v, hinj, hadj⟩
    apply hno23
    refine ⟨col, v, hinj, fun i => ⟨?_, hadj i⟩⟩
    intro heq
    have h1 := hinj heq
    have hval := congrArg Fin.val h1
    change i.val = (i.val + 1) % 12 at hval
    have hi := i.isLt
    omega
  · obtain ⟨col, v, hinj, hadj⟩ := h24 f hsym
    exact ⟨col, v, hinj, fun i => (hadj i).2⟩

#print axioms referee_canonical_multicolourRamsey_c12_eq_24
#print axioms referee_canonical_multicolourGraphRamsey_c12_eq_24
#print axioms referee_erdos_555_r3_c12_isLeast_24
#print axioms referee_strict_raw_r3_c12_eq_24
#print axioms referee_strict_raw_r3_c12_eq_24_add1

set_option pp.all true
#check @referee_canonical_multicolourRamsey_c12_eq_24
#check @referee_canonical_multicolourGraphRamsey_c12_eq_24
#check @referee_erdos_555_r3_c12_isLeast_24
#check @referee_strict_raw_r3_c12_eq_24
#check @referee_strict_raw_r3_c12_eq_24_add1

end RefereeR3C12
