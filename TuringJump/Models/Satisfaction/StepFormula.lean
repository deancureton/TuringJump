module

public import TuringJump.Models.Satisfaction.Recursion
public import TuringJump.Models.Satisfaction.AssignmentOperations

/-! Literal finite syntax for constructor inspection in set satisfaction.
Numeric constructor tags are fixed finite-ordinal parameters, not meta-level
formula arguments. -/

@[expose] public section
namespace TuringJump.Models.SetSatisfaction
open FirstOrder FirstOrder.Language


/-- Inspect the actual binary syntax constructor code tag(pair(i,j)). -/
noncomputable def binaryTagFormula {α : Type} (ω z a m tag i j c : α) :
    membershipLanguage.Formula α :=
  (numericPairingFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
      (Sum.inl i) (Sum.inl j) (Sum.inr ()) ⊓
    numericPairingFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
      (Sum.inl tag) (Sum.inr ()) (Sum.inl c)).iExs Unit


/-- The semantic relation of the fixed binary constructor inspection. -/
def BinaryTagRelation (ω a m tag i j c : SetUniverse) : Prop :=
  ∃ p : SetUniverse, NaturalPairingRelation ω a m i j p ∧
    NaturalPairingRelation ω a m tag p c

theorem realize_binaryTagFormula_relation {α : Type} (ω z a m tag i j c : α)
    (v : α → SetUniverse) :
    (binaryTagFormula ω z a m tag i j c).Realize v ↔
      BinaryTagRelation (v ω) (v a) (v m) (v tag) (v i) (v j) (v c) := by
  simp only [binaryTagFormula,Formula.realize_iExs,Formula.realize_inf,
    realize_numericPairingFormula,Sum.elim_inl,Sum.elim_inr,BinaryTagRelation]
  exact ⟨fun ⟨p,hp⟩ => ⟨p (),hp⟩,fun ⟨p,hp⟩ => ⟨fun _ => p,hp⟩⟩

/-- Equality constructor: both finite assignment lookups use one actual value. -/
noncomputable def equalityStepFormula {α : Type} (ω z a m tag g c : α) :
    membershipLanguage.Formula α :=
  (binaryTagFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m) (Sum.inl tag)
      (Sum.inr (0 : Fin 3)) (Sum.inr 1) (Sum.inl c) ⊓
    (selectionFormula (Sum.inl g) (Sum.inr 0) (Sum.inr 2) ⊓
      selectionFormula (Sum.inl g) (Sum.inr 1) (Sum.inr 2))).iExs (Fin 3)

/-- Membership constructor: the original set relation is applied to the two
actual assignment entries, without enumerating or counting B. -/
noncomputable def membershipStepFormula {α : Type} (ω z a m tag g c : α) :
    membershipLanguage.Formula α :=
  (binaryTagFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m) (Sum.inl tag)
      (Sum.inr (0 : Fin 4)) (Sum.inr 1) (Sum.inl c) ⊓
    (selectionFormula (Sum.inl g) (Sum.inr 0) (Sum.inr 2) ⊓
      (selectionFormula (Sum.inl g) (Sum.inr 1) (Sum.inr 3) ⊓
        memFormula (Sum.inr 2) (Sum.inr 3)))).iExs (Fin 4)

/-- Implication constructor: validity and truth are looked up in the actual
preceding relation sets. -/
noncomputable def implicationStepFormula {α : Type} (ω z a m tag V T g c : α) :
    membershipLanguage.Formula α :=
  (binaryTagFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m) (Sum.inl tag)
      (Sum.inr (0 : Fin 2)) (Sum.inr 1) (Sum.inl c) ⊓
    (memFormula (Sum.inr 0) (Sum.inl V) ⊓
      (memFormula (Sum.inr 1) (Sum.inl V) ⊓
        (selectionFormula (Sum.inl T) (Sum.inr 0) (Sum.inl g)).imp
          (selectionFormula (Sum.inl T) (Sum.inr 1) (Sum.inl g))))).iExs (Fin 2)

theorem realize_equalityStepFormula {α : Type} (ω z a m tag g c : α)
    (v : α → SetUniverse) :
    (equalityStepFormula ω z a m tag g c).Realize v ↔
      ∃ i j x : SetUniverse,
        BinaryTagRelation (v ω) (v a) (v m) (v tag) i j (v c) ∧
        ZFSet.pair i.value x.value ∈ (v g).value ∧
          ZFSet.pair j.value x.value ∈ (v g).value := by
  simp only [equalityStepFormula,Formula.realize_iExs,Formula.realize_inf,
    realize_binaryTagFormula_relation,realize_selectionFormula,Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun ⟨b,hb⟩ => ⟨b 0,b 1,b 2,hb⟩,
    fun ⟨i,j,x,h⟩ => ⟨![i,j,x],h⟩⟩

theorem realize_membershipStepFormula {α : Type} (ω z a m tag g c : α)
    (v : α → SetUniverse) :
    (membershipStepFormula ω z a m tag g c).Realize v ↔
      ∃ i j x y : SetUniverse,
        BinaryTagRelation (v ω) (v a) (v m) (v tag) i j (v c) ∧
        ZFSet.pair i.value x.value ∈ (v g).value ∧
          ZFSet.pair j.value y.value ∈ (v g).value ∧ x.value ∈ y.value := by
  simp only [membershipStepFormula,Formula.realize_iExs,Formula.realize_inf,
    realize_binaryTagFormula_relation,realize_selectionFormula,realize_memFormula,
    Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun ⟨b,hb⟩ => ⟨b 0,b 1,b 2,b 3,hb⟩,
    fun ⟨i,j,x,y,h⟩ => ⟨![i,j,x,y],h⟩⟩

theorem realize_implicationStepFormula {α : Type} (ω z a m tag V T g c : α)
    (v : α → SetUniverse) :
    (implicationStepFormula ω z a m tag V T g c).Realize v ↔
      ∃ i j : SetUniverse,
        BinaryTagRelation (v ω) (v a) (v m) (v tag) i j (v c) ∧
        i.value ∈ (v V).value ∧ j.value ∈ (v V).value ∧
          (ZFSet.pair i.value (v g).value ∈ (v T).value →
            ZFSet.pair j.value (v g).value ∈ (v T).value) := by
  simp only [implicationStepFormula,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_imp,realize_binaryTagFormula_relation,realize_selectionFormula,
    realize_memFormula,Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun ⟨b,hb⟩ => ⟨b 0,b 1,hb⟩,
    fun ⟨i,j,h⟩ => ⟨![i,j],h⟩⟩

theorem naturalPairingRelation_iff (ω z a m x y c : SetUniverse)
    (h : ActualArithmeticGraphAxioms ω z a m) :
    NaturalPairingRelation ω a m x y c ↔
      ∃ i j, x = finiteOrdinal i ∧ y = finiteOrdinal j ∧ c = finiteOrdinal (Nat.pair i j) := by
  have hs := h.pairing_iff _ _ _ _ ![x,y,c]
  constructor
  · intro hp
    obtain ⟨t,ht,hp⟩ := hs.mp hp
    exact ⟨t 0,t 1,ht 0,ht 1,(ht 2).trans (congrArg finiteOrdinal hp)⟩
  · rintro ⟨i,j,hx,hy,hc⟩
    exact hs.mpr ⟨![i,j,Nat.pair i j],by intro k; fin_cases k <;> assumption,rfl⟩

/-- Numeric content of a binary syntax-code test, with no formula variables
remaining in the semantic statement. -/
theorem binaryTagRelation_iff (ω z a m : SetUniverse)
    (h : ActualArithmeticGraphAxioms ω z a m) (tag c : ℕ) (i j : SetUniverse) :
    BinaryTagRelation ω a m (finiteOrdinal tag) i j (finiteOrdinal c) ↔
      ∃ x y, i = finiteOrdinal x ∧ j = finiteOrdinal y ∧
        c = Nat.pair tag (Nat.pair x y) := by
  simp only [BinaryTagRelation,naturalPairingRelation_iff ω z a m _ _ _ h]
  constructor
  · rintro ⟨p,⟨x,y,hx,hy,hp⟩,⟨t,q,ht,hq,hc⟩⟩
    have ht' : t = tag := finiteOrdinal_injective ht.symm
    have hq' : q = Nat.pair x y := finiteOrdinal_injective (hq.symm.trans hp)
    exact ⟨x,y,hx,hy,by simpa only [ht',hq'] using finiteOrdinal_injective hc⟩
  · rintro ⟨x,y,hx,hy,hc⟩
    exact ⟨finiteOrdinal (Nat.pair x y),⟨x,y,hx,hy,rfl⟩,
      ⟨tag,Nat.pair x y,rfl,rfl,congrArg finiteOrdinal hc⟩⟩

/-- One literal finite validity step. Zero is the falsum code, and the four
nonzero tags are actual numerical parameters. -/
noncomputable def validityStepFormula {α : Type}
    (ω z a m one two three four V c : α) : membershipLanguage.Formula α :=
  (Term.var c).equal (Term.var z) ⊔
  ((binaryTagFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m) (Sum.inl one)
    (Sum.inr (0 : Fin 2)) (Sum.inr 1) (Sum.inl c)).iExs (Fin 2)) ⊔
  ((binaryTagFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m) (Sum.inl two)
    (Sum.inr (0 : Fin 2)) (Sum.inr 1) (Sum.inl c)).iExs (Fin 2)) ⊔
  ((binaryTagFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m) (Sum.inl three)
      (Sum.inr (0 : Fin 2)) (Sum.inr 1) (Sum.inl c) ⊓
    (memFormula (Sum.inr 0) (Sum.inl V) ⊓ memFormula (Sum.inr 1) (Sum.inl V))).iExs (Fin 2)) ⊔
  ((numericPairingFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
      (Sum.inl four) (Sum.inr ()) (Sum.inl c) ⊓
    memFormula (Sum.inr ()) (Sum.inl V)).iExs Unit)

theorem realize_validityStepFormula {α : Type}
    (ω z a m one two three four V c : α) (v : α → SetUniverse) :
    (validityStepFormula ω z a m one two three four V c).Realize v ↔
      ((((v c = v z ∨
        ∃ i j : SetUniverse, BinaryTagRelation (v ω) (v a) (v m) (v one) i j (v c)) ∨
        ∃ i j : SetUniverse, BinaryTagRelation (v ω) (v a) (v m) (v two) i j (v c)) ∨
        ∃ i j : SetUniverse, BinaryTagRelation (v ω) (v a) (v m) (v three) i j (v c) ∧
          i.value ∈ (v V).value ∧ j.value ∈ (v V).value) ∨
        ∃ child : SetUniverse, NaturalPairingRelation (v ω) (v a) (v m) (v four) child (v c) ∧
          child.value ∈ (v V).value) := by
  simp only [validityStepFormula,Formula.realize_sup,Formula.realize_iExs,
    Formula.realize_inf,realize_binaryTagFormula_relation,realize_numericPairingFormula,
    realize_memFormula,Sum.elim_inl,Sum.elim_inr]
  refine or_congr (or_congr (or_congr (or_congr Iff.rfl ?_) ?_) ?_) ?_
  · exact ⟨fun ⟨b,hb⟩ => ⟨b 0,b 1,hb⟩,fun ⟨i,j,h⟩ => ⟨![i,j],h⟩⟩
  · exact ⟨fun ⟨b,hb⟩ => ⟨b 0,b 1,hb⟩,fun ⟨i,j,h⟩ => ⟨![i,j],h⟩⟩
  · exact ⟨fun ⟨b,hb⟩ => ⟨b 0,b 1,hb⟩,fun ⟨i,j,h⟩ => ⟨![i,j],h⟩⟩
  · exact ⟨fun ⟨b,hb⟩ => ⟨b (),hb⟩,fun ⟨i,h⟩ => ⟨fun _ => i,h⟩⟩

/-- The helper's literal bounded cons formula has the original ambient set
semantics too; no satisfaction set or recursion premise is used. -/
theorem realize_consFormula_ambient (v : Fin 5 → SetUniverse) :
    FiniteAssignmentOperations.consFormula.Realize v ↔
      DeltaZero.consRelation.Satisfies (· ∈ ·) (fun i => (v i).value) := by
  rw [FiniteAssignmentOperations.consFormula,Formula.realize_relabel,
    BoundedFormula.realize_toFormula]
  change DeltaZero.consRelation.compile.Realize Empty.elim v ↔ _
  rw [DeltaZero.realize_compile,DeltaZero.satisfies_setUniverse]

/-- A pushed assignment is actually selected and queried, rather than supplied
as an assumed graph operation or a meta-level function symbol. -/
noncomputable def pushedTruthFormula {α : Type} (ω B T child g x : α) :
    membershipLanguage.Formula α :=
  (FiniteAssignmentOperations.consFormula.relabel
      (![Sum.inl ω,Sum.inl B,Sum.inl x,Sum.inl g,Sum.inr ()] : Fin 5 → α ⊕ Unit) ⊓
    selectionFormula (Sum.inl T) (Sum.inl child) (Sum.inr ())).iExs Unit

theorem realize_pushedTruthFormula {α : Type} (ω B T child g x : α)
    (v : α → SetUniverse) :
    (pushedTruthFormula ω B T child g x).Realize v ↔
      ∃ h : ZFSet, DeltaZero.consRelation.Satisfies (· ∈ ·)
        ![(v ω).value,(v B).value,(v x).value,(v g).value,h] ∧
          ZFSet.pair (v child).value h ∈ (v T).value := by
  simp only [pushedTruthFormula,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_relabel,realize_consFormula_ambient,realize_selectionFormula,
    Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨b,hb,ht⟩
    refine ⟨(b ()).value,?_,ht⟩
    convert hb using 1
    funext i
    fin_cases i <;> rfl
  · rintro ⟨h,hc,ht⟩
    refine ⟨fun _ => ⟨h⟩,?_,ht⟩
    convert hc using 1
    funext i
    fin_cases i <;> rfl

/-- Universal constructor, with original B-bounded quantification and the
helper's fully realized literal finite-assignment push test. -/
noncomputable def universalStepFormula {α : Type} (ω z a m tag B V T g c : α) :
    membershipLanguage.Formula α :=
  (numericPairingFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
      (Sum.inl tag) (Sum.inr ()) (Sum.inl c) ⊓
    (memFormula (Sum.inr ()) (Sum.inl V) ⊓
      ((memFormula (Sum.inr ()) (Sum.inl (Sum.inl B))).imp
        (pushedTruthFormula (Sum.inl (Sum.inl ω)) (Sum.inl (Sum.inl B))
          (Sum.inl (Sum.inl T)) (Sum.inl (Sum.inr ()))
          (Sum.inl (Sum.inl g)) (Sum.inr ()))).iAlls Unit)).iExs Unit

theorem realize_universalStepFormula {α : Type} (ω z a m tag B V T g c : α)
    (v : α → SetUniverse) :
    (universalStepFormula ω z a m tag B V T g c).Realize v ↔
      ∃ child : SetUniverse,
        NaturalPairingRelation (v ω) (v a) (v m) (v tag) child (v c) ∧
        child.value ∈ (v V).value ∧ ∀ x : ZFSet, x ∈ (v B).value →
          ∃ h : ZFSet, DeltaZero.consRelation.Satisfies (· ∈ ·)
            ![(v ω).value,(v B).value,x,(v g).value,h] ∧
              ZFSet.pair child.value h ∈ (v T).value := by
  simp only [universalStepFormula,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_iAlls,Formula.realize_imp,realize_numericPairingFormula,
    realize_memFormula,realize_pushedTruthFormula,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨b,hp,hv,hs⟩
    exact ⟨b (),hp,hv,fun x hx => hs (fun _ => ⟨x⟩) hx⟩
  · rintro ⟨child,hp,hv,hs⟩
    exact ⟨fun _ => child,hp,hv,fun x hx => hs (x ()).value hx⟩

/-- One finite pure-membership truth-step formula. Its fixed tags correspond to
equality, membership, implication and universal quantification. -/
noncomputable def truthStepFormula {α : Type}
    (ω z a m one two three four B V T g c : α) : membershipLanguage.Formula α :=
  equalityStepFormula ω z a m one g c ⊔ membershipStepFormula ω z a m two g c ⊔
    implicationStepFormula ω z a m three V T g c ⊔
      universalStepFormula ω z a m four B V T g c

private theorem sequence_lookup_iff (B : ZFSet) (w : List B) (i : ℕ) (y : ZFSet) :
    ZFSet.pair (finiteOrdinal i).value y ∈ CodedCollapse.sequenceCode B w ↔
      ∃ x : B, w[i]? = some x ∧ x.val = y := by
  rw [CodedCollapse.pair_mem_sequenceCode]
  constructor
  · rintro ⟨hi,he⟩
    exact ⟨w[i],(List.getElem?_eq_some_iff).mpr ⟨hi,rfl⟩,he⟩
  · rintro ⟨x,hx,he⟩
    obtain ⟨hi,hv⟩ := List.getElem?_eq_some_iff.mp hx
    exact ⟨hi,hv ▸ he⟩

private theorem equalityStep_relation_iff (ω z a m : SetUniverse)
    (h : ActualArithmeticGraphAxioms ω z a m) (B : ZFSet) (c : ℕ) (w : List B) :
    (∃ i j x : SetUniverse,
      BinaryTagRelation ω a m (finiteOrdinal 1) i j (finiteOrdinal c) ∧
      ZFSet.pair i.value x.value ∈ CodedCollapse.sequenceCode B w ∧
      ZFSet.pair j.value x.value ∈ CodedCollapse.sequenceCode B w) ↔
      ∃ i j, c = Nat.pair 1 (Nat.pair i j) ∧ listEqual B w i j := by
  constructor
  · rintro ⟨i,j,x,hcode,hi,hj⟩
    obtain ⟨u,v,rfl,rfl,hc⟩ := (binaryTagRelation_iff ω z a m h 1 c i j).mp hcode
    obtain ⟨y,hy,he⟩ := (sequence_lookup_iff B w u x.value).mp hi
    obtain ⟨z,hz,hf⟩ := (sequence_lookup_iff B w v x.value).mp hj
    have hyz : y = z := Subtype.ext (he.trans hf.symm)
    exact ⟨u,v,hc,y,hy,hyz.symm ▸ hz⟩
  · rintro ⟨i,j,hc,x,hx,hy⟩
    exact ⟨finiteOrdinal i,finiteOrdinal j,⟨x.val⟩,
      (binaryTagRelation_iff ω z a m h 1 c _ _).mpr ⟨i,j,rfl,rfl,hc⟩,
      (sequence_lookup_iff B w i x.val).mpr ⟨x,hx,rfl⟩,
      (sequence_lookup_iff B w j x.val).mpr ⟨x,hy,rfl⟩⟩

private theorem membershipStep_relation_iff (ω z a m : SetUniverse)
    (h : ActualArithmeticGraphAxioms ω z a m) (B : ZFSet) (c : ℕ) (w : List B) :
    (∃ i j x y : SetUniverse,
      BinaryTagRelation ω a m (finiteOrdinal 2) i j (finiteOrdinal c) ∧
      ZFSet.pair i.value x.value ∈ CodedCollapse.sequenceCode B w ∧
      ZFSet.pair j.value y.value ∈ CodedCollapse.sequenceCode B w ∧ x.value ∈ y.value) ↔
      ∃ i j, c = Nat.pair 2 (Nat.pair i j) ∧ listMember B w i j := by
  constructor
  · rintro ⟨i,j,x,y,hcode,hi,hj,hxy⟩
    obtain ⟨u,v,rfl,rfl,hc⟩ := (binaryTagRelation_iff ω z a m h 2 c i j).mp hcode
    obtain ⟨x',hx,he⟩ := (sequence_lookup_iff B w u x.value).mp hi
    obtain ⟨y',hy,hf⟩ := (sequence_lookup_iff B w v y.value).mp hj
    exact ⟨u,v,hc,x',y',hx,hy,by simpa only [he,hf] using hxy⟩
  · rintro ⟨i,j,hc,x,y,hx,hy,hxy⟩
    exact ⟨finiteOrdinal i,finiteOrdinal j,⟨x.val⟩,⟨y.val⟩,
      (binaryTagRelation_iff ω z a m h 2 c _ _).mpr ⟨i,j,rfl,rfl,hc⟩,
      (sequence_lookup_iff B w i x.val).mpr ⟨x,hx,rfl⟩,
      (sequence_lookup_iff B w j y.val).mpr ⟨y,hy,rfl⟩,hxy⟩

private theorem implicationStep_relation_iff (ω z a m : SetUniverse)
    (h : ActualArithmeticGraphAxioms ω z a m) (B V T : ZFSet) (c : ℕ) (w : List B) :
    (∃ i j : SetUniverse,
      BinaryTagRelation ω a m (finiteOrdinal 3) i j (finiteOrdinal c) ∧
      i.value ∈ V ∧ j.value ∈ V ∧
      (ZFSet.pair i.value (CodedCollapse.sequenceCode B w) ∈ T →
        ZFSet.pair j.value (CodedCollapse.sequenceCode B w) ∈ T)) ↔
      ∃ i j, c = Coding.MembershipSyntax.impCode i j ∧
        (finiteOrdinal i).value ∈ V ∧ (finiteOrdinal j).value ∈ V ∧
        (ZFSet.pair (finiteOrdinal i).value (CodedCollapse.sequenceCode B w) ∈ T →
          ZFSet.pair (finiteOrdinal j).value (CodedCollapse.sequenceCode B w) ∈ T) := by
  constructor
  · rintro ⟨i,j,hcode,hi,hj,ht⟩
    obtain ⟨u,v,rfl,rfl,hc⟩ := (binaryTagRelation_iff ω z a m h 3 c i j).mp hcode
    exact ⟨u,v,hc,hi,hj,ht⟩
  · rintro ⟨i,j,hc,hi,hj,ht⟩
    exact ⟨finiteOrdinal i,finiteOrdinal j,
      (binaryTagRelation_iff ω z a m h 3 c _ _).mpr ⟨i,j,rfl,rfl,hc⟩,hi,hj,ht⟩

private theorem universalStep_relation_iff (ω z a m : SetUniverse)
    (h : ActualArithmeticGraphAxioms ω z a m) (B V T : ZFSet) (c : ℕ) (w : List B) :
    (∃ child : SetUniverse,
      NaturalPairingRelation ω a m (finiteOrdinal 4) child (finiteOrdinal c) ∧
      child.value ∈ V ∧ ∀ x : ZFSet, x ∈ B →
        ∃ out : ZFSet, DeltaZero.consRelation.Satisfies (· ∈ ·)
          ![ω.value,B,x,CodedCollapse.sequenceCode B w,out] ∧
          ZFSet.pair child.value out ∈ T) ↔
      ∃ child, c = Coding.MembershipSyntax.allCode child ∧
        (finiteOrdinal child).value ∈ V ∧ ∀ x : B,
          ZFSet.pair (finiteOrdinal child).value (CodedCollapse.sequenceCode B (x::w)) ∈ T := by
  have hω : ω = omega := (h.recognize _ _ _ _).1
  constructor
  · rintro ⟨child,hcode,hv,ht⟩
    obtain ⟨tag,k,htag,rfl,hc⟩ := (naturalPairingRelation_iff ω z a m _ _ _ h).mp hcode
    have htag' : tag = 4 := finiteOrdinal_injective htag.symm
    refine ⟨k,by simpa only [htag',Coding.MembershipSyntax.allCode] using finiteOrdinal_injective hc,hv,?_⟩
    intro x
    obtain ⟨out,hout,htruth⟩ := ht x.val x.property
    rw [hω] at hout
    have he := (FiniteAssignmentOperations.consRelation_sequenceCode_iff B x w out).mp hout
    exact he ▸ htruth
  · rintro ⟨child,hc,hv,ht⟩
    refine ⟨finiteOrdinal child,
      (naturalPairingRelation_iff ω z a m _ _ _ h).mpr
        ⟨4,child,rfl,rfl,congrArg finiteOrdinal hc⟩,hv,?_⟩
    intro x hx
    let y : B := ⟨x,hx⟩
    refine ⟨CodedCollapse.sequenceCode B (y::w),?_,ht y⟩
    rw [hω]
    exact (FiniteAssignmentOperations.consRelation_sequenceCode_iff B y w _).mpr rfl

/-- Canonical parameter interpretation for the single finite truth-step formula. -/
noncomputable def stepValuation (ω z a m : SetUniverse) (B V T : ZFSet) (c : ℕ) (w : List B) :
    Fin 13 → SetUniverse :=
  ![ω,z,a,m,finiteOrdinal 1,finiteOrdinal 2,finiteOrdinal 3,finiteOrdinal 4,
    ⟨B⟩,⟨V⟩,⟨T⟩,⟨CodedCollapse.sequenceCode B w⟩,finiteOrdinal c]

/-- Exact semantics of one fixed finite formula for the actual code-recursive
truth step, on every finite original set assignment and arbitrary prior sets. -/
theorem realize_truthStepFormula (ω z a m : SetUniverse)
    (h : ActualArithmeticGraphAxioms ω z a m) (B V T : ZFSet) (c : ℕ) (w : List B) :
    (truthStepFormula (0 : Fin 13) 1 2 3 4 5 6 7 8 9 10 11 12).Realize
      (stepValuation ω z a m B V T c w) ↔
      truthStep B (fun i => (finiteOrdinal i).value ∈ V)
        (fun i v => ZFSet.pair (finiteOrdinal i).value (CodedCollapse.sequenceCode B v) ∈ T) c w := by
  rw [truthStepFormula,Formula.realize_sup,Formula.realize_sup,Formula.realize_sup,
    realize_equalityStepFormula,realize_membershipStepFormula,
    realize_implicationStepFormula,realize_universalStepFormula]
  simp only [stepValuation,Matrix.cons_val]
  rw [equalityStep_relation_iff ω z a m h B c w,
    membershipStep_relation_iff ω z a m h B c w,
    implicationStep_relation_iff ω z a m h B V T c w,
    universalStep_relation_iff ω z a m h B V T c w]
  unfold truthStep
  simp only [or_assoc]

private theorem exists_binaryTag_iff (ω z a m : SetUniverse)
    (h : ActualArithmeticGraphAxioms ω z a m) (tag c : ℕ)
    (P : SetUniverse → SetUniverse → Prop) :
    (∃ i j : SetUniverse, BinaryTagRelation ω a m (finiteOrdinal tag) i j (finiteOrdinal c) ∧ P i j) ↔
      ∃ i j : ℕ, c = Nat.pair tag (Nat.pair i j) ∧ P (finiteOrdinal i) (finiteOrdinal j) := by
  constructor
  · rintro ⟨i,j,hc,hp⟩
    obtain ⟨x,y,rfl,rfl,he⟩ := (binaryTagRelation_iff ω z a m h tag c i j).mp hc
    exact ⟨x,y,he,hp⟩
  · rintro ⟨i,j,hc,hp⟩
    exact ⟨finiteOrdinal i,finiteOrdinal j,
      (binaryTagRelation_iff ω z a m h tag c _ _).mpr ⟨i,j,rfl,rfl,hc⟩,hp⟩

/-- Exact semantics of the fixed validity step for any preceding validity set.
No syntax or intended-validity property is assumed of V. -/
theorem realize_validityStepFormula_correct (ω z a m : SetUniverse)
    (h : ActualArithmeticGraphAxioms ω z a m) (B V T : ZFSet) (c : ℕ) (w : List B) :
    (validityStepFormula (0 : Fin 13) 1 2 3 4 5 6 7 9 12).Realize
      (stepValuation ω z a m B V T c w) ↔
      validityStep (fun i => (finiteOrdinal i).value ∈ V) c := by
  rw [realize_validityStepFormula]
  simp only [stepValuation,Matrix.cons_val]
  have hz : z = finiteOrdinal 0 := (h.recognize _ _ _ _).2.1
  rw [hz]
  have h0 : finiteOrdinal c = finiteOrdinal 0 ↔ c = 0 :=
    ⟨fun h => finiteOrdinal_injective h,congrArg finiteOrdinal⟩
  have htag (tag : ℕ) :
      (∃ i j : SetUniverse, BinaryTagRelation ω a m (finiteOrdinal tag) i j (finiteOrdinal c)) ↔
        ∃ i j : ℕ, c = Nat.pair tag (Nat.pair i j) := by
    simpa only [and_true] using exists_binaryTag_iff ω z a m h tag c (fun _ _ => True)
  rw [h0,htag 1,htag 2,exists_binaryTag_iff ω z a m h 3 c]
  have hall :
      (∃ child : SetUniverse, NaturalPairingRelation ω a m (finiteOrdinal 4) child (finiteOrdinal c) ∧
        child.value ∈ V) ↔
        ∃ child : ℕ, c = Coding.MembershipSyntax.allCode child ∧ (finiteOrdinal child).value ∈ V := by
    simp only [naturalPairingRelation_iff ω z a m _ _ _ h]
    constructor
    · rintro ⟨child,⟨tag,k,ht,hk,hc⟩,hv⟩
      have ht' : tag = 4 := finiteOrdinal_injective ht.symm
      exact ⟨k,by simpa only [ht',Coding.MembershipSyntax.allCode] using finiteOrdinal_injective hc,
        hk ▸ hv⟩
    · rintro ⟨child,hc,hv⟩
      exact ⟨finiteOrdinal child,⟨4,child,rfl,rfl,congrArg finiteOrdinal hc⟩,hv⟩
  rw [hall]
  unfold validityStep
  simp only [or_assoc,Coding.MembershipSyntax.impCode]

end TuringJump.Models.SetSatisfaction
