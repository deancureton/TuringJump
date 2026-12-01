module

public import TuringJump.Coding.Arithmetic.PairingRecognition
public import TuringJump.Coding.Relations.FunctionRecognition
public import TuringJump.Coding.Primitive.Clauses

/-! # Literal arithmetic builtin graphs for computation clauses -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

/-- The four extra symbols have exactly the order used by
`PrimitiveClauses.semanticAssignment`. -/
def computationBuiltin (g : ℕ → ℕ) (i : Fin 4) : ℕ → ℕ :=
  if i = 0 then Nat.succ else if i = 1 then fun n => n.unpair.1
  else if i = 2 then fun n => n.unpair.2 else g

/-- The compiler's builtin assignment agrees definitionally at every slot. -/
theorem computationBuiltin_eq_semanticAssignment (c : PrimitiveCode) (g : ℕ → ℕ)
    (F : PrimitiveCode.Assignment c) (i : Fin 4) :
    computationBuiltin g i = PrimitiveCode.semanticAssignment c g F (Sum.inr i) := rfl

/-- Only membership on the recognized number domain is observed. -/
def computationTrace (U : RelationCode 1) {domain : RelationCode 1}
    (E : ℕ ≃ DecodedDomain domain) : Set ℕ := {n | decodedUnary U (E n).1}

/-- Projection graphs use the actual arithmetic pairing template. The oracle
branch outputs the successor of zero or zero, with both arguments guarded. -/
def ComputationBuiltinGraph (domain : RelationCode 1) (successor : RelationCode 2)
    (add mul : RelationCode 3) (zero : ClassicalDegree) (U : RelationCode 1)
    (i : Fin 4) (x y : ClassicalDegree) : Prop :=
  if i = 0 then normalizedBinary domain successor x y
  else if i = 1 then decodedUnary domain x ∧ decodedUnary domain y ∧
    ∃ w, decodedUnary domain w ∧ PairingGraph domain successor add mul y w x
  else if i = 2 then decodedUnary domain x ∧ decodedUnary domain y ∧
    ∃ w, decodedUnary domain w ∧ PairingGraph domain successor add mul w y x
  else decodedUnary domain x ∧ decodedUnary domain y ∧
    ((decodedUnary U x ∧ decodedBinary successor zero y) ∨
      (¬ decodedUnary U x ∧ y = zero))

/-- A guarded relation known on natural indices is globally the same graph.
No validity of the ambient arguments is assumed. -/
theorem guarded_graph_iff {domain : RelationCode 1} (E : ℕ ≃ DecodedDomain domain)
    (R : ClassicalDegree → ClassicalDegree → Prop) (f : ℕ → ℕ)
    (guard : ∀ x y, R x y → decodedUnary domain x ∧ decodedUnary domain y)
    (h : ∀ m n, R (E m).1 (E n).1 ↔ n = f m) (v : Fin 2 → ClassicalDegree) :
    R (v 0) (v 1) ↔ ∃ b : Fin 2 → ℕ,
      (∀ j, v j = (E (b j)).1) ∧ b 1 = f (b 0) := by
  constructor
  · intro hv
    obtain ⟨hx,hy⟩ := guard _ _ hv
    let b : Fin 2 → ℕ := ![E.symm ⟨v 0,hx⟩, E.symm ⟨v 1,hy⟩]
    have hb (j) : v j = (E (b j)).1 := by
      fin_cases j
      · exact (congrArg Subtype.val (E.apply_symm_apply ⟨v 0,hx⟩)).symm
      · exact (congrArg Subtype.val (E.apply_symm_apply ⟨v 1,hy⟩)).symm
    exact ⟨b,hb,(h _ _).mp (by rw [← hb 0,← hb 1]; exact hv)⟩
  · rintro ⟨b,hb,hf⟩
    rw [hb 0,hb 1]
    exact (h _ _).mpr hf

/-- Pairing is globally exact, including all three guards. -/
theorem pairingGraph_global_iff (domain : RelationCode 1) (successor : RelationCode 2)
    (add mul : RelationCode 3) (E : ℕ ≃ DecodedDomain domain)
    (hp : ∀ i j k, PairingGraph domain successor add mul (E i).1 (E j).1 (E k).1 ↔
      k = Nat.pair i j) (v : Fin 3 → ClassicalDegree) :
    PairingGraph domain successor add mul (v 0) (v 1) (v 2) ↔
      ∃ b : Fin 3 → ℕ, (∀ j, v j = (E (b j)).1) ∧ b 2 = Nat.pair (b 0) (b 1) := by
  constructor
  · intro hv
    let b : Fin 3 → ℕ := ![E.symm ⟨v 0,hv.1⟩,E.symm ⟨v 1,hv.2.1⟩,
      E.symm ⟨v 2,hv.2.2.1⟩]
    have hb (j) : v j = (E (b j)).1 := by
      fin_cases j
      · exact (congrArg Subtype.val (E.apply_symm_apply ⟨v 0,hv.1⟩)).symm
      · exact (congrArg Subtype.val (E.apply_symm_apply ⟨v 1,hv.2.1⟩)).symm
      · exact (congrArg Subtype.val (E.apply_symm_apply ⟨v 2,hv.2.2.1⟩)).symm
    exact ⟨b,hb,(hp _ _ _).mp (by rw [← hb 0,← hb 1,← hb 2]; exact hv)⟩
  · rintro ⟨b,hb,hp'⟩
    rw [hb 0,hb 1,hb 2]
    exact (hp _ _ _).mpr hp'

/-- Exact builtin semantics on a recognized standard presentation. -/
theorem computationBuiltinGraph_iff (domain : RelationCode 1) (successor : RelationCode 2)
    (add mul : RelationCode 3) (zero : ClassicalDegree) (U : RelationCode 1)
    (E : ℕ ≃ DecodedDomain domain) (hz : (E 0).1 = zero)
    (hs : ∀ m n, decodedBinary successor (E m).1 (E n).1 ↔ n = m+1)
    (hp : ∀ i j k, PairingGraph domain successor add mul (E i).1 (E j).1 (E k).1 ↔
      k = Nat.pair i j) (i : Fin 4) (m n : ℕ) :
    ComputationBuiltinGraph domain successor add mul zero U i (E m).1 (E n).1 ↔
      n = computationBuiltin (characteristic (computationTrace U E)) i m := by
  classical
  have inj (a b : ℕ) : (E a).1 = (E b).1 ↔ a = b :=
    ⟨fun h => E.injective (Subtype.ext h),fun h => congrArg (fun k => (E k).1) h⟩
  fin_cases i
  · simp [ComputationBuiltinGraph,normalizedBinary,computationBuiltin,hs,(E m).2,(E n).2]
  · change (decodedUnary domain (E m).1 ∧ decodedUnary domain (E n).1 ∧
      ∃ w, decodedUnary domain w ∧ PairingGraph domain successor add mul (E n).1 w (E m).1) ↔
        n = m.unpair.1
    constructor
    · rintro ⟨_,_,w,hw,h⟩
      let k := E.symm ⟨w,hw⟩
      have hk : (E k).1 = w := congrArg Subtype.val (E.apply_symm_apply _)
      have he := (hp n k m).mp (by rw [hk]; exact h)
      rw [he,Nat.unpair_pair]
    · intro hn
      refine ⟨(E m).2,(E n).2,(E m.unpair.2).1,(E _).2,(hp _ _ _).mpr ?_⟩
      rw [hn,Nat.pair_unpair]
  · change (decodedUnary domain (E m).1 ∧ decodedUnary domain (E n).1 ∧
      ∃ w, decodedUnary domain w ∧ PairingGraph domain successor add mul w (E n).1 (E m).1) ↔
        n = m.unpair.2
    constructor
    · rintro ⟨_,_,w,hw,h⟩
      let k := E.symm ⟨w,hw⟩
      have hk : (E k).1 = w := congrArg Subtype.val (E.apply_symm_apply _)
      have he := (hp k n m).mp (by rw [hk]; exact h)
      rw [he,Nat.unpair_pair]
    · intro hn
      refine ⟨(E m).2,(E n).2,(E m.unpair.1).1,(E _).2,(hp _ _ _).mpr ?_⟩
      rw [hn,Nat.pair_unpair]
  · change (decodedUnary domain (E m).1 ∧ decodedUnary domain (E n).1 ∧
      ((decodedUnary U (E m).1 ∧ decodedBinary successor zero (E n).1) ∨
        (¬ decodedUnary U (E m).1 ∧ (E n).1 = zero))) ↔
          n = characteristic (computationTrace U E) m
    rw [← hz,hs,inj]
    by_cases hu : decodedUnary U (E m).1
    · simp [hu,characteristic,computationTrace,(E m).2,(E n).2]
    · simp [hu,characteristic,computationTrace,(E m).2,(E n).2]


end TuringJump.Coding
