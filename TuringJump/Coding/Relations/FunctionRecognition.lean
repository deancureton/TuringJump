module

public import TuringJump.Coding.Primitive.GraphCodes
public import TuringJump.Coding.Standard.Recognition

/-! # Recognizing actual total functions by finite relation codes -/

@[expose] public section

namespace TuringJump.Coding

/-- The graph is explicitly restricted to the recognized number domain. -/
def normalizedBinary (domain : RelationCode 1) (p : RelationCode 2)
    (x y : ClassicalDegree) : Prop :=
  decodedUnary domain x ∧ decodedUnary domain y ∧ decodedBinary p x y

/-- A literal finite first-order total-function condition. -/
def FunctionAxioms (domain : RelationCode 1) (p : RelationCode 2) : Prop :=
  ∀ x, decodedUnary domain x →
    ∃! y, decodedUnary domain y ∧ decodedBinary p x y

theorem functionAxioms_iff (domain : RelationCode 1) (p : RelationCode 2)
    (E : ℕ ≃ DecodedDomain domain) :
    FunctionAxioms domain p ↔
      ∀ m, ∃! n, decodedBinary p (E m).1 (E n).1 := by
  constructor
  · intro h m
    obtain ⟨y,⟨hy,hg⟩,hu⟩ := h (E m).1 (E m).2
    let n := E.symm ⟨y,hy⟩
    have hn : (E n).1 = y := congrArg Subtype.val (E.apply_symm_apply _)
    refine ⟨n,by change decodedBinary p (E m).1 (E n).1; rw [hn]; exact hg,?_⟩
    intro k hk
    apply E.injective
    apply Subtype.ext
    exact (hu (E k).1 ⟨(E k).2,hk⟩).trans hn.symm
  · intro h x hx
    let m := E.symm ⟨x,hx⟩
    have hm : (E m).1 = x := congrArg Subtype.val (E.apply_symm_apply _)
    obtain ⟨n,hn,hu⟩ := h m
    refine ⟨(E n).1,⟨(E n).2,by rw [← hm]; exact hn⟩,?_⟩
    rintro y ⟨hy,hg⟩
    let k := E.symm ⟨y,hy⟩
    have hk : (E k).1 = y := congrArg Subtype.val (E.apply_symm_apply _)
    have he : k = n := hu k (by change decodedBinary p (E m).1 (E k).1; rw [hk,hm]; exact hg)
    exact hk.symm.trans (congrArg (fun i => (E i).1) he)

/-- The function is constructed from unique graph values. -/
theorem exists_function_of_axioms (domain : RelationCode 1) (p : RelationCode 2)
    (E : ℕ ≃ DecodedDomain domain) (h : FunctionAxioms domain p) :
    ∃ f : ℕ → ℕ, ∀ m n, decodedBinary p (E m).1 (E n).1 ↔ n = f m := by
  classical
  have he := (functionAxioms_iff domain p E).mp h
  choose f hf using fun m => ExistsUnique.exists (he m)
  refine ⟨f,?_⟩
  intro m n
  constructor
  · intro hn
    exact ExistsUnique.unique (he m) hn (hf m)
  · intro hn
    simpa only [hn] using hf m

theorem normalizedBinary_iff (domain : RelationCode 1) (p : RelationCode 2)
    (E : ℕ ≃ DecodedDomain domain) (f : ℕ → ℕ)
    (hf : ∀ m n, decodedBinary p (E m).1 (E n).1 ↔ n = f m)
    (x y : ClassicalDegree) :
    normalizedBinary domain p x y ↔
      ∃ m n, x = (E m).1 ∧ y = (E n).1 ∧ n = f m := by
  constructor
  · rintro ⟨hx,hy,hg⟩
    let m := E.symm ⟨x,hx⟩
    let n := E.symm ⟨y,hy⟩
    have hm : (E m).1 = x := congrArg Subtype.val (E.apply_symm_apply _)
    have hn : (E n).1 = y := congrArg Subtype.val (E.apply_symm_apply _)
    exact ⟨m,n,hm.symm,hn.symm,(hf m n).mp (by rw [hm,hn]; exact hg)⟩
  · rintro ⟨m,n,rfl,rfl,hn⟩
    exact ⟨(E m).2,(E n).2,(hf m n).mpr hn⟩

/-- Every actual function has genuine finite graph parameters in every
recognized standard presentation. No degree bound is asserted. -/
theorem exists_function_code (domain : RelationCode 1)
    (E : ℕ ≃ DecodedDomain domain) (f : ℕ → ℕ) :
    ∃ p : RelationCode 2, FunctionAxioms domain p ∧
      ∀ m n, decodedBinary p (E m).1 (E n).1 ↔ n = f m := by
  obtain ⟨p,hp⟩ := PrimitiveCode.exists_functionGraphCode_on
    (fun n => (E n).1) (fun _ _ h => E.injective (Subtype.ext h)) f
  refine ⟨p,(functionAxioms_iff domain p E).mpr ?_,hp⟩
  intro m
  exact ⟨f m,(hp m (f m)).mpr rfl,fun n hn => (hp m n).mp hn⟩

end TuringJump.Coding
