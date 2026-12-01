module

public import TuringJump.Models.IndexedCohen.ColumnFactorization
public import TuringJump.Models.ZF.IndexedCohenHalfColumns

/-! Exact simultaneous factorization at two prechosen disjoint columns. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.IndexedCohen.Coding

/-- Coordinates outside both retained columns. -/
def twoColumnComplement {I : ZFSet} (j₀ j₁ : ℕ ↪ I) : Set I :=
  columnComplement j₀ ∩ columnComplement j₁

/-- The two columns are disjoint, including all their indices. -/
def ColumnsDisjoint {I : ZFSet} (j₀ j₁ : ℕ ↪ I) : Prop :=
  ∀ n m, j₀ n ≠ j₁ m

theorem twoColumn_agree {I : ZFSet} (j₀ j₁ : ℕ ↪ I)
    (hd : ColumnsDisjoint j₀ j₁) (p₀ p₁ : Condition ℕ) :
    (Condition.map j₀ p₀).Agree (Condition.map j₁ p₁) := by
  intro i a b ha hb
  obtain ⟨n,rfl,_⟩ := Condition.mem_map.mp ha
  obtain ⟨m,hm,_⟩ := Condition.mem_map.mp hb
  exact False.elim (hd n m hm.symm)

theorem twoColumn_rest_agree {I : ZFSet} (j₀ j₁ : ℕ ↪ I)
    (hd : ColumnsDisjoint j₀ j₁) (p₀ p₁ : Condition ℕ)
    (r : Condition (twoColumnComplement j₀ j₁)) :
    (Condition.union (Condition.map j₀ p₀) (Condition.map j₁ p₁)
      (twoColumn_agree j₀ j₁ hd p₀ p₁)).Agree
      (Condition.map (Function.Embedding.subtype _) r) := by
  intro i a b ha hb
  obtain ⟨k,rfl,_⟩ := Condition.mem_map.mp hb
  rcases Condition.mem_union.mp ha with ha | ha
  · obtain ⟨n,hn,_⟩ := Condition.mem_map.mp ha
    exact False.elim (k.property.1 ⟨n,hn⟩)
  · obtain ⟨n,hn,_⟩ := Condition.mem_map.mp ha
    exact False.elim (k.property.2 ⟨n,hn⟩)

/-- Paste all three finite graphs; zero bits and arbitrary holes are retained. -/
noncomputable def twoColumnPaste {I : ZFSet} (j₀ j₁ : ℕ ↪ I)
    (hd : ColumnsDisjoint j₀ j₁) (p₀ p₁ : Condition ℕ)
    (r : Condition (twoColumnComplement j₀ j₁)) : Condition I :=
  Condition.union (Condition.union (Condition.map j₀ p₀) (Condition.map j₁ p₁)
    (twoColumn_agree j₀ j₁ hd p₀ p₁))
    (Condition.map (Function.Embedding.subtype _) r)
    (twoColumn_rest_agree j₀ j₁ hd p₀ p₁ r)

@[simp] theorem mem_twoColumnPaste {I : ZFSet} (j₀ j₁ : ℕ ↪ I)
    (hd : ColumnsDisjoint j₀ j₁) (p₀ p₁ : Condition ℕ)
    (r : Condition (twoColumnComplement j₀ j₁)) (i : I) (b : Bool) :
    (twoColumnPaste j₀ j₁ hd p₀ p₁ r).Mem i b ↔
      ((∃ n, j₀ n = i ∧ p₀.Mem n b) ∨ (∃ n, j₁ n = i ∧ p₁.Mem n b)) ∨
      ∃ k : twoColumnComplement j₀ j₁, k.val = i ∧ r.Mem k b := by
  simp only [twoColumnPaste,Condition.mem_union,Condition.mem_map]
  rfl

@[simp] theorem columnProjection₀_twoColumnPaste {I : ZFSet} (j₀ j₁ : ℕ ↪ I)
    (hd : ColumnsDisjoint j₀ j₁) (p₀ p₁ : Condition ℕ)
    (r : Condition (twoColumnComplement j₀ j₁)) :
    columnProjection j₀ (twoColumnPaste j₀ j₁ hd p₀ p₁ r) = p₀ := by
  apply Condition.ext
  ext ⟨n,b⟩
  change (columnProjection j₀ _).Mem n b ↔ p₀.Mem n b
  rw [mem_columnProjection,mem_twoColumnPaste]
  constructor
  · rintro ((⟨m,hm,hb⟩ | ⟨m,hm,_⟩) | ⟨k,hk,_⟩)
    · exact j₀.injective hm ▸ hb
    · exact False.elim (hd n m hm.symm)
    · exact False.elim (k.property.1 ⟨n,hk.symm⟩)
  · exact fun hb => Or.inl (Or.inl ⟨n,rfl,hb⟩)

@[simp] theorem columnProjection₁_twoColumnPaste {I : ZFSet} (j₀ j₁ : ℕ ↪ I)
    (hd : ColumnsDisjoint j₀ j₁) (p₀ p₁ : Condition ℕ)
    (r : Condition (twoColumnComplement j₀ j₁)) :
    columnProjection j₁ (twoColumnPaste j₀ j₁ hd p₀ p₁ r) = p₁ := by
  apply Condition.ext
  ext ⟨n,b⟩
  change (columnProjection j₁ _).Mem n b ↔ p₁.Mem n b
  rw [mem_columnProjection,mem_twoColumnPaste]
  constructor
  · rintro ((⟨m,hm,_⟩ | ⟨m,hm,hb⟩) | ⟨k,hk,_⟩)
    · exact False.elim (hd m n hm)
    · exact j₁.injective hm ▸ hb
    · exact False.elim (k.property.2 ⟨n,hk.symm⟩)
  · exact fun hb => Or.inl (Or.inr ⟨n,rfl,hb⟩)

@[simp] theorem restrict_twoColumnPaste {I : ZFSet} (j₀ j₁ : ℕ ↪ I)
    (hd : ColumnsDisjoint j₀ j₁) (p₀ p₁ : Condition ℕ)
    (r : Condition (twoColumnComplement j₀ j₁)) :
    (twoColumnPaste j₀ j₁ hd p₀ p₁ r).restrict (twoColumnComplement j₀ j₁) = r := by
  apply Condition.ext
  ext ⟨i,b⟩
  change (_ : Condition (twoColumnComplement j₀ j₁)).Mem i b ↔ r.Mem i b
  rw [Condition.mem_restrict,mem_twoColumnPaste]
  constructor
  · rintro ((⟨n,hn,_⟩ | ⟨n,hn,_⟩) | ⟨k,hk,hb⟩)
    · exact False.elim (i.property.1 ⟨n,hn⟩)
    · exact False.elim (i.property.2 ⟨n,hn⟩)
    · exact Subtype.ext hk ▸ hb
  · exact fun hb => Or.inr ⟨i,rfl,hb⟩

@[simp] theorem twoColumnPaste_projections {I : ZFSet} (j₀ j₁ : ℕ ↪ I)
    (hd : ColumnsDisjoint j₀ j₁) (p : Condition I) :
    twoColumnPaste j₀ j₁ hd (columnProjection j₀ p) (columnProjection j₁ p)
      (p.restrict (twoColumnComplement j₀ j₁)) = p := by
  classical
  apply Condition.ext
  ext ⟨i,b⟩
  change (twoColumnPaste j₀ j₁ hd _ _ _).Mem i b ↔ p.Mem i b
  rw [mem_twoColumnPaste]
  constructor
  · rintro ((⟨n,rfl,hb⟩ | ⟨n,rfl,hb⟩) | ⟨k,rfl,hb⟩)
    · exact (mem_columnProjection _ _ _ _).mp hb
    · exact (mem_columnProjection _ _ _ _).mp hb
    · exact Condition.mem_restrict.mp hb
  · intro hb
    by_cases h₀ : i ∈ Set.range j₀
    · obtain ⟨n,rfl⟩ := h₀
      exact Or.inl (Or.inl ⟨n,rfl,(mem_columnProjection _ _ _ _).mpr hb⟩)
    · by_cases h₁ : i ∈ Set.range j₁
      · obtain ⟨n,rfl⟩ := h₁
        exact Or.inl (Or.inr ⟨n,rfl,(mem_columnProjection _ _ _ _).mpr hb⟩)
      · exact Or.inr ⟨⟨i,h₀,h₁⟩,rfl,Condition.mem_restrict.mpr hb⟩

/-- A full simultaneous finite order isomorphism, preserving both columns. -/
noncomputable def twoColumnFactorOrderIso {I : ZFSet} (j₀ j₁ : ℕ ↪ I)
    (hd : ColumnsDisjoint j₀ j₁) :
    Condition I ≃o ((Condition ℕ × Condition ℕ) × Condition (twoColumnComplement j₀ j₁)) where
  toFun p := ((columnProjection j₀ p,columnProjection j₁ p),p.restrict _)
  invFun p := twoColumnPaste j₀ j₁ hd p.1.1 p.1.2 p.2
  left_inv := twoColumnPaste_projections j₀ j₁ hd
  right_inv p := by simp
  map_rel_iff' := by
    intro p q
    change ((columnProjection j₀ p ≤ columnProjection j₀ q ∧
      columnProjection j₁ p ≤ columnProjection j₁ q) ∧ p.restrict _ ≤ q.restrict _) ↔ p ≤ q
    constructor
    · rintro ⟨⟨h₀,h₁⟩,hr⟩
      rw [Condition.le_iff] at h₀ h₁ hr ⊢
      intro i b hb
      classical
      by_cases hi : i ∈ Set.range j₀
      · obtain ⟨n,rfl⟩ := hi
        exact (mem_columnProjection _ _ _ _).mp (h₀ n b ((mem_columnProjection _ _ _ _).mpr hb))
      · by_cases hj : i ∈ Set.range j₁
        · obtain ⟨n,rfl⟩ := hj
          exact (mem_columnProjection _ _ _ _).mp (h₁ n b ((mem_columnProjection _ _ _ _).mpr hb))
        · exact Condition.mem_restrict.mp (hr ⟨i,hi,hj⟩ b (Condition.mem_restrict.mpr hb))
    · intro h
      exact ⟨⟨columnProjection_mono j₀ h,columnProjection_mono j₁ h⟩,Condition.restrict_mono _ h⟩


private theorem retained_intersection {M A B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hA : A ∈ M) (hB : B ∈ M) :
    A.sep (fun z => z ∈ B) ∈ M := by
  let v : Fin 2 → membershipSetStructure M := ![⟨⟨A⟩,hA⟩,⟨⟨B⟩,hB⟩]
  exact ZFSetClosure.deltaZero_sep_mem hM hZF (.mem 2 1 : DeltaZero 3) v


private theorem restrictedConditionSet_inter {I : ZFSet} (S T : Set I) :
    restrictedConditionSet (S ∩ T) =
      (restrictedConditionSet S).sep (fun z => z ∈ restrictedConditionSet T) := by
  ext z
  constructor
  · intro hz
    obtain ⟨p,rfl⟩ := mem_conditionSet.mp (ZFSet.sep_subset hz)
    have hp := code_mem_restrictedConditionSet.mp hz
    exact ZFSet.mem_sep.mpr ⟨code_mem_restrictedConditionSet.mpr (fun i hi => (hp hi).1),
      code_mem_restrictedConditionSet.mpr (fun i hi => (hp hi).2)⟩
  · intro hz
    obtain ⟨hs,ht⟩ := ZFSet.mem_sep.mp hz
    obtain ⟨p,rfl⟩ := mem_conditionSet.mp (ZFSet.sep_subset hs)
    exact code_mem_restrictedConditionSet.mpr (fun i hi =>
      ⟨code_mem_restrictedConditionSet.mp hs hi,code_mem_restrictedConditionSet.mp ht hi⟩)

/-- Retains the actual full family of off-both finite graphs. -/
theorem twoColumnComplementConditionSet_mem_zf {M I : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (hI : I ∈ M) (hP : conditionSet I ∈ M) (j₀ j₁ : ℕ ↪ I)
    (h₀ : columnIndexFunctionGraph j₀ ∈ M) (h₁ : columnIndexFunctionGraph j₁ ∈ M) :
    restrictedConditionSet (twoColumnComplement j₀ j₁) ∈ M := by
  rw [twoColumnComplement,restrictedConditionSet_inter]
  exact retained_intersection hM hZF
    (columnComplementConditionSet_mem_zf hM hZF hw hI hP j₀ h₀)
    (columnComplementConditionSet_mem_zf hM hZF hw hI hP j₁ h₁)

open WordPairCohenGroundEmbedding SetForcing in
/-- Full factor into two actual Nat Cohen factors and the original off-both codes. -/
noncomputable def fullTwoColumnFactorOrderIso {I : ZFSet.{0}} (j₀ j₁ : ℕ ↪ I)
    (hd : ColumnsDisjoint j₀ j₁) :
    letI := natCohenPreorder
    CodedCondition (conditionSet I) ≃o CodedCondition
      (ZFSet.prod (ZFSet.prod natCohenConditionSet natCohenConditionSet)
        (restrictedConditionSet (twoColumnComplement j₀ j₁))) := by
  letI := natCohenPreorder
  let n : (Condition ℕ × Condition ℕ) ≃o
      CodedCondition (ZFSet.prod natCohenConditionSet natCohenConditionSet) :=
    { toFun p := productCondition (natConditionOrderIso p.1) (natConditionOrderIso p.2)
      invFun p := (natConditionOrderIso.symm (productConditionEquiv _ _ p).1,
        natConditionOrderIso.symm (productConditionEquiv _ _ p).2)
      left_inv p := by simp
      right_inv p := by simp
      map_rel_iff' := by
        intro p q
        change productCondition (natConditionOrderIso p.1) (natConditionOrderIso p.2) ≤
          productCondition (natConditionOrderIso q.1) (natConditionOrderIso q.2) ↔ _
        rw [productCondition_le_iff]
        simp only [OrderIso.le_iff_le]; rfl }
  let e : ((Condition ℕ × Condition ℕ) × Condition (twoColumnComplement j₀ j₁)) ≃o
      CodedCondition (ZFSet.prod (ZFSet.prod natCohenConditionSet natCohenConditionSet)
        (restrictedConditionSet (twoColumnComplement j₀ j₁))) :=
    { toFun p := productCondition (n p.1) (restrictedOrderEquiv _ p.2)
      invFun p := (n.symm (productConditionEquiv _ _ p).1,
        (restrictedOrderEquiv _).symm (productConditionEquiv _ _ p).2)
      left_inv p := by simp
      right_inv p := by simp
      map_rel_iff' := by
        intro p q
        change productCondition (n p.1) (restrictedOrderEquiv _ p.2) ≤
          productCondition (n q.1) (restrictedOrderEquiv _ q.2) ↔ _
        rw [productCondition_le_iff]
        simp only [OrderIso.le_iff_le]; rfl }
  exact (orderEquiv I).symm.trans ((twoColumnFactorOrderIso j₀ j₁ hd).trans e)

/-- Exact protection of a nice parameter supported off both designated columns. -/
theorem eval_offBoth_restrictedPFilter {I : ZFSet} (j₀ j₁ : ℕ ↪ I)
    {top : Condition I} {ν : ZFSet} (hν : HasNiceShape top ν)
    (hs : nameSupport ν ⊆ twoColumnComplement j₀ j₁)
    (ht : (↑top.support : Set I) ⊆ twoColumnComplement j₀ j₁)
    (F : Order.PFilter (CodedCondition (conditionSet I))) (hF : orderEquiv I top ∈ F) :
    codedNameEval (CodedCondition.val ''
      (restrictedPFilter (twoColumnComplement j₀ j₁) F :
        Set (CodedCondition (restrictedConditionSet (twoColumnComplement j₀ j₁)))))
      (restrictedName (twoColumnComplement j₀ j₁) ν) =
      codedNameEval (CodedCondition.val '' (F : Set (CodedCondition (conditionSet I)))) ν :=
  eval_restrictedPFilter hν (twoColumnComplement j₀ j₁) hs ht F hF

/-- Original labels for the off-both finite restriction. -/
noncomputable def twoComplementConditionCode {I : ZFSet} (j₀ j₁ : ℕ ↪ I)
    (p : Condition I) : ZFSet :=
  code (Condition.map (Function.Embedding.subtype (fun i => i ∈ twoColumnComplement j₀ j₁))
    (p.restrict (twoColumnComplement j₀ j₁)))

@[simp] theorem mem_twoComplementConditionCode {I : ZFSet} (j₀ j₁ : ℕ ↪ I)
    (p : Condition I) (z : ZFSet) :
    z ∈ twoComplementConditionCode j₀ j₁ p ↔
      z ∈ complementConditionCode j₀ p ∧ z ∈ complementConditionCode j₁ p := by
  rw [mem_complementConditionCode,mem_complementConditionCode]
  constructor
  · intro hz
    obtain ⟨⟨i,b⟩,hb,rfl⟩ := mem_code.mp hz
    obtain ⟨k,hk,hkbit⟩ := Condition.mem_map.mp hb
    have hp : p.Mem i b := hk ▸ Condition.mem_restrict.mp hkbit
    have hi : i ∈ twoColumnComplement j₀ j₁ := hk ▸ k.property
    exact ⟨⟨entryCode_mem_code.mpr hp,ZFSet.pair_mem_prod.mpr
      ⟨(val_mem_columnComplementSet j₀ i).mpr hi.1,finiteOrdinal_mem_omega b.toNat⟩⟩,
      ⟨entryCode_mem_code.mpr hp,ZFSet.pair_mem_prod.mpr
      ⟨(val_mem_columnComplementSet j₁ i).mpr hi.2,finiteOrdinal_mem_omega b.toNat⟩⟩⟩
  · rintro ⟨⟨hp,h₀⟩,_,h₁⟩
    obtain ⟨⟨i,b⟩,hb,rfl⟩ := mem_code.mp hp
    have hi : i ∈ twoColumnComplement j₀ j₁ :=
      ⟨(val_mem_columnComplementSet j₀ i).mp (ZFSet.pair_mem_prod.mp h₀).1,
       (val_mem_columnComplementSet j₁ i).mp (ZFSet.pair_mem_prod.mp h₁).1⟩
    exact entryCode_mem_code.mpr (Condition.mem_map.mpr
      ⟨⟨i,hi⟩,rfl,Condition.mem_restrict.mpr hb⟩)

open WordPairCohenGroundEmbedding in
@[simp] theorem fullTwoColumnFactorOrderIso_code {I : ZFSet.{0}} (j₀ j₁ : ℕ ↪ I)
    (hd : ColumnsDisjoint j₀ j₁) (p : Condition I) :
    letI := natCohenPreorder
    (fullTwoColumnFactorOrderIso j₀ j₁ hd (orderEquiv I p)).val =
      ZFSet.pair (ZFSet.pair (natConditionCode (columnProjection j₀ p))
        (natConditionCode (columnProjection j₁ p))) (twoComplementConditionCode j₀ j₁ p) := by
  let := natCohenPreorder
  change ZFSet.pair (ZFSet.pair
    (natConditionCode (columnProjection j₀ ((orderEquiv I).symm (orderEquiv I p))))
    (natConditionCode (columnProjection j₁ ((orderEquiv I).symm (orderEquiv I p)))))
    (twoComplementConditionCode j₀ j₁ ((orderEquiv I).symm (orderEquiv I p))) = _
  simp only [OrderIso.symm_apply_apply]

/-- Literal full simultaneous factor graph. -/
noncomputable def twoColumnFactorGraph {I : ZFSet} (j₀ j₁ : ℕ ↪ I) : ZFSet :=
  ZFSet.range (fun p : Condition I => ZFSet.pair (code p)
    (ZFSet.pair (ZFSet.pair (natConditionCode (columnProjection j₀ p))
      (natConditionCode (columnProjection j₁ p))) (twoComplementConditionCode j₀ j₁ p)))

private theorem columnFactorGraph_pair {I : ZFSet} (j : ℕ ↪ I) (p : Condition I)
    (a r : ZFSet) : ZFSet.pair (code p) (ZFSet.pair a r) ∈ columnFactorGraph j ↔
    a = natConditionCode (columnProjection j p) ∧ r = complementConditionCode j p := by
  rw [columnFactorGraph,ZFSet.mem_range]
  constructor
  · rintro ⟨q,hq⟩
    have he := ZFSet.pair_injective hq
    have hqp := code_injective he.1
    subst q
    exact ZFSet.pair_injective he.2.symm
  · rintro ⟨rfl,rfl⟩; exact ⟨p,rfl⟩


-- B,P,T,L,N,R,R0,R1,G0,G1,T0,T1; z; p,t,l,r,a,b,r0,r1,t0,t1.
private def twoColumnFactorTest : DeltaZero 13 :=
  (.existsMem 1 (.existsMem 2 (.existsMem 3 (.existsMem 5 (.existsMem 4 (.existsMem 4 (.existsMem 6 (.existsMem 7 (.existsMem 10 (.existsMem 11 (.and (.orderedPairTest 12 13 14) (.and (.orderedPairTest 14 15 16) (.and (.orderedPairTest 15 17 18) (.and (.orderedPairTest 21 17 19) (.and (.pairMemTest 8 13 21) (.and (.orderedPairTest 22 18 20) (.and (.pairMemTest 9 13 22) (.and (.allMem 19 (DeltaZero.equivalenceTest (.mem 23 20) (.mem 23 16))) (.allMem 16 (.mem 23 19))))))))))))))))))))

private theorem satisfies_twoColumnFactorTest (v : Fin 13 → ZFSet) :
    twoColumnFactorTest.Satisfies (· ∈ ·) v ↔
      ∃ p ∈ v 1, ∃ t ∈ v 2, ∃ l ∈ v 3, ∃ r ∈ v 5,
      ∃ a ∈ v 4, ∃ b ∈ v 4, ∃ r₀ ∈ v 6, ∃ r₁ ∈ v 7,
      ∃ t₀ ∈ v 10, ∃ t₁ ∈ v 11,
        v 12 = ZFSet.pair p t ∧ t = ZFSet.pair l r ∧ l = ZFSet.pair a b ∧
        t₀ = ZFSet.pair a r₀ ∧ ZFSet.pair p t₀ ∈ v 8 ∧
        t₁ = ZFSet.pair b r₁ ∧ ZFSet.pair p t₁ ∈ v 9 ∧
        (∀ z ∈ r₀, z ∈ r₁ ↔ z ∈ r) ∧ (∀ z ∈ r, z ∈ r₀) := by
  simp only [twoColumnFactorTest,DeltaZero.satisfies_existsMem,
    DeltaZero.satisfies_orderedPairTest,DeltaZero.satisfies_pairMemTest,
    DeltaZero.Satisfies,DeltaZero.satisfies_equivalenceTest]
  rfl

open WordPairCohenGroundEmbedding in
private theorem twoColumnFactorTest_iff {I : ZFSet.{0}} (j₀ j₁ : ℕ ↪ I) (B z : ZFSet) :
    twoColumnFactorTest.Satisfies (· ∈ ·)
      ![B,conditionSet I,
        ZFSet.prod (ZFSet.prod natCohenConditionSet natCohenConditionSet)
          (restrictedConditionSet (twoColumnComplement j₀ j₁)),
        ZFSet.prod natCohenConditionSet natCohenConditionSet,natCohenConditionSet,
        restrictedConditionSet (twoColumnComplement j₀ j₁),
        restrictedConditionSet (columnComplement j₀),restrictedConditionSet (columnComplement j₁),
        columnFactorGraph j₀,columnFactorGraph j₁,
        ZFSet.prod natCohenConditionSet (restrictedConditionSet (columnComplement j₀)),
        ZFSet.prod natCohenConditionSet (restrictedConditionSet (columnComplement j₁)),z] ↔
      z ∈ twoColumnFactorGraph j₀ j₁ := by
  rw [satisfies_twoColumnFactorTest,twoColumnFactorGraph,ZFSet.mem_range]
  constructor
  · rintro ⟨c,hc,t,_,l,_,r,_,a,_,b,_,r₀,_,r₁,_,t₀,_,t₁,_,hz,ht,hl,ht₀,hg₀,ht₁,hg₁,he,hr⟩
    obtain ⟨p,rfl⟩ := mem_conditionSet.mp hc
    change ZFSet.pair (code p) t₀ ∈ columnFactorGraph j₀ at hg₀
    change ZFSet.pair (code p) t₁ ∈ columnFactorGraph j₁ at hg₁
    change z = ZFSet.pair (code p) t at hz
    rw [ht₀,columnFactorGraph_pair] at hg₀
    rw [ht₁,columnFactorGraph_pair] at hg₁
    have hr' : r = twoComplementConditionCode j₀ j₁ p := by
      ext x
      rw [mem_twoComplementConditionCode,← hg₀.2,← hg₁.2]
      exact ⟨fun hx => ⟨hr x hx,(he x (hr x hx)).mpr hx⟩,
        fun hx => (he x hx.1).mp hx.2⟩
    refine ⟨p,?_⟩
    rw [ht,hl,hg₀.1,hg₁.1,hr'] at hz
    exact hz.symm
  · rintro ⟨p,rfl⟩
    have h₀ : natConditionCode (columnProjection j₀ p) ∈ natCohenConditionSet :=
      (mem_natCohenConditionSet _).mpr ⟨_,rfl⟩
    have h₁ : natConditionCode (columnProjection j₁ p) ∈ natCohenConditionSet :=
      (mem_natCohenConditionSet _).mpr ⟨_,rfl⟩
    have hr : twoComplementConditionCode j₀ j₁ p ∈ restrictedConditionSet (twoColumnComplement j₀ j₁) :=
      code_mem_restrictedConditionSet.mpr (support_map_subtype _ _)
    have hr₀ : complementConditionCode j₀ p ∈ restrictedConditionSet (columnComplement j₀) :=
      code_mem_restrictedConditionSet.mpr (support_map_subtype _ _)
    have hr₁ : complementConditionCode j₁ p ∈ restrictedConditionSet (columnComplement j₁) :=
      code_mem_restrictedConditionSet.mpr (support_map_subtype _ _)
    refine ⟨code p,mem_conditionSet.mpr ⟨p,rfl⟩,_,
      ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨h₀,h₁⟩,hr⟩,_,
      ZFSet.pair_mem_prod.mpr ⟨h₀,h₁⟩,_,hr,_,h₀,_,h₁,_,hr₀,_,hr₁,_,
      ZFSet.pair_mem_prod.mpr ⟨h₀,hr₀⟩,_,ZFSet.pair_mem_prod.mpr ⟨h₁,hr₁⟩,
      rfl,rfl,rfl,rfl,(columnFactorGraph_pair _ _ _ _).mpr ⟨rfl,rfl⟩,
      rfl,(columnFactorGraph_pair _ _ _ _).mpr ⟨rfl,rfl⟩,?_,?_⟩
    · intro x hx
      rw [mem_twoComplementConditionCode]
      exact (and_iff_right hx).symm
    · intro x hx
      exact (mem_twoComplementConditionCode _ _ _ _).mp hx |>.1

open WordPairCohenGroundEmbedding in
/-- The complete simultaneous table is retained in the original ZF ground.
Its construction combines two retained full tables, preserving their common
source condition and intersecting their actual complementary finite graphs. -/
theorem twoColumnFactorGraph_mem_zf {M I : ZFSet.{0}} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (hI : I ∈ M) (hP : conditionSet I ∈ M) (j₀ j₁ : ℕ ↪ I)
    (h₀ : columnIndexFunctionGraph j₀ ∈ M) (h₁ : columnIndexFunctionGraph j₁ ∈ M) :
    twoColumnFactorGraph j₀ j₁ ∈ M := by
  have hN := natCohenConditionSet_mem_zf hM hZF hw
  have hR := twoColumnComplementConditionSet_mem_zf hM hZF hw hI hP j₀ j₁ h₀ h₁
  have hR₀ := columnComplementConditionSet_mem_zf hM hZF hw hI hP j₀ h₀
  have hR₁ := columnComplementConditionSet_mem_zf hM hZF hw hI hP j₁ h₁
  have hG₀ := columnFactorGraph_mem_zf hM hZF hw hI hP j₀ h₀
  have hG₁ := columnFactorGraph_mem_zf hM hZF hw hI hP j₁ h₁
  let L := ZFSet.prod natCohenConditionSet natCohenConditionSet
  have hL : L ∈ M := ZFSetClosure.prod_mem hM hZF hN hN
  let T := ZFSet.prod L (restrictedConditionSet (twoColumnComplement j₀ j₁))
  have hT : T ∈ M := ZFSetClosure.prod_mem hM hZF hL hR
  let T₀ := ZFSet.prod natCohenConditionSet (restrictedConditionSet (columnComplement j₀))
  let T₁ := ZFSet.prod natCohenConditionSet (restrictedConditionSet (columnComplement j₁))
  have hT₀ : T₀ ∈ M := ZFSetClosure.prod_mem hM hZF hN hR₀
  have hT₁ : T₁ ∈ M := ZFSetClosure.prod_mem hM hZF hN hR₁
  let B := ZFSet.prod (conditionSet I) T
  have hB : B ∈ M := ZFSetClosure.prod_mem hM hZF hP hT
  let v : Fin 12 → membershipSetStructure M :=
    ![⟨⟨B⟩,hB⟩,⟨⟨conditionSet I⟩,hP⟩,⟨⟨T⟩,hT⟩,⟨⟨L⟩,hL⟩,⟨⟨natCohenConditionSet⟩,hN⟩,
      ⟨⟨restrictedConditionSet (twoColumnComplement j₀ j₁)⟩,hR⟩,
      ⟨⟨restrictedConditionSet (columnComplement j₀)⟩,hR₀⟩,
      ⟨⟨restrictedConditionSet (columnComplement j₁)⟩,hR₁⟩,
      ⟨⟨columnFactorGraph j₀⟩,hG₀⟩,⟨⟨columnFactorGraph j₁⟩,hG₁⟩,⟨⟨T₀⟩,hT₀⟩,⟨⟨T₁⟩,hT₁⟩]
  have hs := ZFSetClosure.deltaZero_sep_mem hM hZF twoColumnFactorTest v
  have he : ZFSet.sep (fun z => twoColumnFactorTest.Satisfies
      (fun x y : SetUniverse => x.value ∈ y.value)
      (Fin.snoc (fun i => (v i).val) ⟨z⟩)) B = twoColumnFactorGraph j₀ j₁ := by
    ext z
    rw [ZFSet.mem_sep,DeltaZero.satisfies_setUniverse]
    have hv : (fun i => (Fin.snoc (α := fun _ => SetUniverse) (fun i => (v i).val) ⟨z⟩ i).value) =
        ![B,conditionSet I,T,L,natCohenConditionSet,
          restrictedConditionSet (twoColumnComplement j₀ j₁),
          restrictedConditionSet (columnComplement j₀),restrictedConditionSet (columnComplement j₁),
          columnFactorGraph j₀,columnFactorGraph j₁,T₀,T₁,z] := by
      funext i; fin_cases i <;> rfl
    rw [hv,twoColumnFactorTest_iff]
    apply and_iff_right_of_imp
    intro hz
    obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨mem_conditionSet.mpr ⟨p,rfl⟩,
      ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr
        ⟨(mem_natCohenConditionSet _).mpr ⟨_,rfl⟩,(mem_natCohenConditionSet _).mpr ⟨_,rfl⟩⟩,
        code_mem_restrictedConditionSet.mpr (support_map_subtype _ _)⟩⟩
  exact he ▸ hs

theorem twoColumnComplementOrderTable_mem_zf {M I : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (hI : I ∈ M) (hP : conditionSet I ∈ M)
    (hO : SetForcing.forcingOrderTable (P := conditionSet I) ∈ M)
    (j₀ j₁ : ℕ ↪ I) (h₀ : columnIndexFunctionGraph j₀ ∈ M)
    (h₁ : columnIndexFunctionGraph j₁ ∈ M) :
    SetForcing.forcingOrderTable (P := restrictedConditionSet (twoColumnComplement j₀ j₁)) ∈ M := by
  have hR := twoColumnComplementConditionSet_mem_zf hM hZF hw hI hP j₀ j₁ h₀ h₁
  let test : DeltaZero 3 := .existsMem 1 (.existsMem 1 (.orderedPairTest 2 3 4))
  let v : Fin 2 → membershipSetStructure M :=
    ![⟨⟨SetForcing.forcingOrderTable (P := conditionSet I)⟩,hO⟩,
      ⟨⟨restrictedConditionSet (twoColumnComplement j₀ j₁)⟩,hR⟩]
  have hs := ZFSetClosure.deltaZero_sep_mem hM hZF test v
  have he : ZFSet.sep (fun z => test.Satisfies
      (fun x y : SetUniverse => x.value ∈ y.value)
      (Fin.snoc (fun i => (v i).val) ⟨z⟩))
      (SetForcing.forcingOrderTable (P := conditionSet I)) =
      SetForcing.forcingOrderTable (P := restrictedConditionSet (twoColumnComplement j₀ j₁)) := by
    ext z
    rw [ZFSet.mem_sep,DeltaZero.satisfies_setUniverse]
    simp only [test,DeltaZero.satisfies_existsMem,DeltaZero.satisfies_orderedPairTest]
    change (z ∈ SetForcing.forcingOrderTable (P := conditionSet I) ∧
      ∃ p ∈ restrictedConditionSet (twoColumnComplement j₀ j₁),
        ∃ q ∈ restrictedConditionSet (twoColumnComplement j₀ j₁), z = ZFSet.pair p q) ↔ _
    constructor
    · rintro ⟨hz,p,hp,q,hq,rfl⟩
      let p' : CodedCondition (restrictedConditionSet (twoColumnComplement j₀ j₁)) := ⟨p,hp⟩
      let q' : CodedCondition (restrictedConditionSet (twoColumnComplement j₀ j₁)) := ⟨q,hq⟩
      apply (SetForcing.pair_mem_forcingOrderTable p' q').mpr
      exact (SetForcing.pair_mem_forcingOrderTable
        (includeRestricted _ p') (includeRestricted _ q')).mp hz
    · intro hz
      obtain ⟨_,p,q,rfl,hpq⟩ := ZFSet.mem_sep.mp hz
      refine ⟨?_,p.val,p.mem,q.val,q.mem,rfl⟩
      exact (SetForcing.pair_mem_forcingOrderTable
        (includeRestricted _ p) (includeRestricted _ q)).mpr hpq
  exact he ▸ hs

open WordPairCohenGroundEmbedding SetForcing.DenseSuborder in
/-- The retained literal graph is exactly the standard forcing embedding table. -/
theorem fullTwoColumnFactor_projectionTable {I : ZFSet.{0}} (j₀ j₁ : ℕ ↪ I) (hd : ColumnsDisjoint j₀ j₁) :
    let := natCohenPreorder
    projectionTable (fullTwoColumnFactorOrderIso j₀ j₁ hd).toOrderEmbedding = twoColumnFactorGraph j₀ j₁ := by
  let := natCohenPreorder
  ext z
  rw [projectionTable,ZFSet.mem_sep,twoColumnFactorGraph,ZFSet.mem_range]
  constructor
  · rintro ⟨_,d,hpair⟩
    obtain ⟨p,rfl⟩ := (orderEquiv I).surjective d
    change z = ZFSet.pair (code p) (fullTwoColumnFactorOrderIso j₀ j₁ hd (orderEquiv I p)).val at hpair
    rw [fullTwoColumnFactorOrderIso_code] at hpair
    exact ⟨p,hpair.symm⟩
  · rintro ⟨p,rfl⟩
    refine ⟨?_,orderEquiv I p,?_⟩
    · exact ZFSet.pair_mem_prod.mpr
        ⟨mem_conditionSet.mpr ⟨p,rfl⟩,ZFSet.pair_mem_prod.mpr
          ⟨ZFSet.pair_mem_prod.mpr ⟨(mem_natCohenConditionSet _).mpr ⟨_,rfl⟩,
            (mem_natCohenConditionSet _).mpr ⟨_,rfl⟩⟩,
            code_mem_restrictedConditionSet.mpr (support_map_subtype _ _)⟩⟩
    · change _ = ZFSet.pair (code p) (fullTwoColumnFactorOrderIso j₀ j₁ hd (orderEquiv I p)).val
      rw [fullTwoColumnFactorOrderIso_code]

open WordPairCohenGroundEmbedding in
/-- The full product order table belongs to the original ZF ground. -/
theorem fullTwoColumnFactorOrderTable_mem_zf {M I : ZFSet.{0}} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (hI : I ∈ M) (hP : conditionSet I ∈ M)
    (hO : SetForcing.forcingOrderTable (P := conditionSet I) ∈ M)
    (j₀ j₁ : ℕ ↪ I) (h₀ : columnIndexFunctionGraph j₀ ∈ M)
    (h₁ : columnIndexFunctionGraph j₁ ∈ M) :
    let := natCohenPreorder
    SetForcing.forcingOrderTable (P := ZFSet.prod (ZFSet.prod natCohenConditionSet natCohenConditionSet)
      (restrictedConditionSet (twoColumnComplement j₀ j₁))) ∈ M := by
  let := natCohenPreorder
  exact productForcingOrderTable_mem_zf hM hZF
    (ZFSetClosure.prod_mem hM hZF (natCohenConditionSet_mem_zf hM hZF hw)
      (natCohenConditionSet_mem_zf hM hZF hw))
    (twoColumnComplementConditionSet_mem_zf hM hZF hw hI hP j₀ j₁ h₀ h₁)
    (productForcingOrderTable_mem_zf hM hZF (natCohenConditionSet_mem_zf hM hZF hw)
      (natCohenConditionSet_mem_zf hM hZF hw) (natCohenOrderTable_mem_zf hM hZF hw)
      (natCohenOrderTable_mem_zf hM hZF hw))
    (twoColumnComplementOrderTable_mem_zf hM hZF hw hI hP hO j₀ j₁ h₀ h₁)

open WordPairCohenGroundEmbedding SetForcing SetForcing.DenseSuborder in
/-- A same-original-ground generic on the full coded product, with exact trace
matching the complete source forcing, not merely its selected column. -/
theorem exists_fullTwoColumnFactor_model_generic_zf {M I : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (hI : I ∈ M) (hP : conditionSet I ∈ M)
    (hO : forcingOrderTable (P := conditionSet I) ∈ M)
    (j₀ j₁ : ℕ ↪ I) (hd : ColumnsDisjoint j₀ j₁)
    (h₀ : columnIndexFunctionGraph j₀ ∈ M) (h₁ : columnIndexFunctionGraph j₁ ∈ M)
    (F : Order.PFilter (CodedCondition (conditionSet I)))
    (hg : ∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ F, p.val ∈ E) :
    letI := natCohenPreorder
    ∃ G : Order.PFilter (CodedCondition (ZFSet.prod (ZFSet.prod natCohenConditionSet natCohenConditionSet)
        (restrictedConditionSet (twoColumnComplement j₀ j₁)))),
      (∀ p, fullTwoColumnFactorOrderIso j₀ j₁ hd p ∈ G ↔ p ∈ F) ∧
      (∀ E ∈ M, CodedDense (ZFSet.prod (ZFSet.prod natCohenConditionSet natCohenConditionSet)
        (restrictedConditionSet (twoColumnComplement j₀ j₁))) E → ∃ q ∈ G, q.val ∈ E) := by
  let := natCohenPreorder
  have hR := twoColumnComplementConditionSet_mem_zf hM hZF hw hI hP j₀ j₁ h₀ h₁
  have hN := ZFSetClosure.prod_mem hM hZF (natCohenConditionSet_mem_zf hM hZF hw)
    (natCohenConditionSet_mem_zf hM hZF hw)
  have hT := ZFSetClosure.prod_mem hM hZF hN hR
  have hOT := fullTwoColumnFactorOrderTable_mem_zf hM hZF hw hI hP hO j₀ j₁ h₀ h₁
  have hId := WordPairCohenGenericTransport.identityProjectionTable_mem_zf hM hZF hP
  have hGraph : projectionTable (fullTwoColumnFactorOrderIso j₀ j₁ hd).toOrderEmbedding ∈ M := by
    rw [fullTwoColumnFactor_projectionTable]
    exact twoColumnFactorGraph_mem_zf hM hZF hw hI hP j₀ j₁ h₀ h₁
  obtain ⟨G,_,_,hmatch,hgeneric⟩ := exists_model_generic_transport_zf hM hZF
    (OrderIso.refl (CodedCondition (conditionSet I))).toOrderEmbedding
    (fullTwoColumnFactorOrderIso j₀ j₁ hd).toOrderEmbedding
    (fun p => ⟨p,le_rfl⟩)
    (fun q => ⟨(fullTwoColumnFactorOrderIso j₀ j₁ hd).symm q,by simp⟩)
    hP hP hT hO hOT hId hGraph F hg
  exact ⟨G,hmatch,hgeneric⟩

open WordPairCohenGroundEmbedding SetForcing in
@[simp] theorem fullTwoColumnFactor_right {I : ZFSet.{0}} (j₀ j₁ : ℕ ↪ I)
    (hd : ColumnsDisjoint j₀ j₁) (p : CodedCondition (conditionSet I)) :
    letI := natCohenPreorder
    (productConditionEquiv _ _ (fullTwoColumnFactorOrderIso j₀ j₁ hd p)).2 =
      projectCondition (twoColumnComplement j₀ j₁) p := by
  let := natCohenPreorder
  obtain ⟨a,rfl⟩ := (orderEquiv I).surjective p
  change (productConditionEquiv _ _ (productCondition
    (productCondition (natConditionOrderIso (columnProjection j₀ ((orderEquiv I).symm (orderEquiv I a))))
      (natConditionOrderIso (columnProjection j₁ ((orderEquiv I).symm (orderEquiv I a)))))
    (restrictedOrderEquiv _ (((orderEquiv I).symm (orderEquiv I a)).restrict _)))).2 = _
  rw [productConditionEquiv_productCondition]
  rfl

open WordPairCohenGroundEmbedding SetForcing in
/-- Exact identification of the actual right factor filter. -/
theorem rightFilter_fullTwoColumnFactor {I : ZFSet.{0}} (j₀ j₁ : ℕ ↪ I) (hd : ColumnsDisjoint j₀ j₁)
    (F : Order.PFilter (CodedCondition (conditionSet I)))
    (G : letI := natCohenPreorder; Order.PFilter (CodedCondition (ZFSet.prod (ZFSet.prod natCohenConditionSet natCohenConditionSet)
      (restrictedConditionSet (twoColumnComplement j₀ j₁)))))
    (hmatch : letI := natCohenPreorder; ∀ p, fullTwoColumnFactorOrderIso j₀ j₁ hd p ∈ G ↔ p ∈ F) :
    letI := natCohenPreorder
    rightFilter G = restrictedPFilter (twoColumnComplement j₀ j₁) F := by
  let := natCohenPreorder
  ext q
  change q ∈ rightFilter G ↔ q ∈ restrictedPFilter (twoColumnComplement j₀ j₁) F
  rw [mem_rightFilter,mem_restrictedPFilter_iff_project]
  constructor
  · rintro ⟨l,hl⟩
    let p := (fullTwoColumnFactorOrderIso j₀ j₁ hd).symm (productCondition l q)
    have he : fullTwoColumnFactorOrderIso j₀ j₁ hd p = productCondition l q :=
      (fullTwoColumnFactorOrderIso j₀ j₁ hd).apply_symm_apply _
    refine ⟨p,(hmatch p).mp (he.symm ▸ hl),?_⟩
    rw [← fullTwoColumnFactor_right j₀ j₁ hd p,he,productConditionEquiv_productCondition]
  · rintro ⟨p,hp,rfl⟩
    refine ⟨(productConditionEquiv _ _ (fullTwoColumnFactorOrderIso j₀ j₁ hd p)).1,?_⟩
    rw [← fullTwoColumnFactor_right j₀ j₁ hd p,productCondition_equiv]
    exact (hmatch p).mpr hp


open WordPairCohenGroundEmbedding SetForcing SetForcing.DenseSuborder in
/-- Full generated-extension equality through the exact complete indexed factor.
Actual original-ZF name recursion supplies membership in both directions. -/
theorem fullTwoColumnFactor_codedExtension_eq_zf {M I : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (hI : I ∈ M) (hP : conditionSet I ∈ M)
    (hO : forcingOrderTable (P := conditionSet I) ∈ M)
    (j₀ j₁ : ℕ ↪ I) (hd : ColumnsDisjoint j₀ j₁)
    (h₀ : columnIndexFunctionGraph j₀ ∈ M) (h₁ : columnIndexFunctionGraph j₁ ∈ M)
    (F : Order.PFilter (CodedCondition (conditionSet I)))
    (G : letI := natCohenPreorder; Order.PFilter (CodedCondition (ZFSet.prod (ZFSet.prod natCohenConditionSet natCohenConditionSet)
      (restrictedConditionSet (twoColumnComplement j₀ j₁)))))
    (hmatch : letI := natCohenPreorder; ∀ p, fullTwoColumnFactorOrderIso j₀ j₁ hd p ∈ G ↔ p ∈ F) :
    letI := natCohenPreorder
    codedExtension M {p | p ∈ genericFilterSet (conditionSet I) F} =
      codedExtension M {q | q ∈ genericFilterSet (ZFSet.prod (ZFSet.prod natCohenConditionSet natCohenConditionSet)
        (restrictedConditionSet (twoColumnComplement j₀ j₁))) G} := by
  let := natCohenPreorder
  have hN := ZFSetClosure.prod_mem hM hZF (natCohenConditionSet_mem_zf hM hZF hw)
    (natCohenConditionSet_mem_zf hM hZF hw)
  have hR := twoColumnComplementConditionSet_mem_zf hM hZF hw hI hP j₀ j₁ h₀ h₁
  have hT := ZFSetClosure.prod_mem hM hZF hN hR
  have hOT := fullTwoColumnFactorOrderTable_mem_zf hM hZF hw hI hP hO j₀ j₁ h₀ h₁
  have hId := WordPairCohenGenericTransport.identityProjectionTable_mem_zf hM hZF hP
  have hGraph : projectionTable (fullTwoColumnFactorOrderIso j₀ j₁ hd).toOrderEmbedding ∈ M := by
    rw [fullTwoColumnFactor_projectionTable]
    exact twoColumnFactorGraph_mem_zf hM hZF hw hI hP j₀ j₁ h₀ h₁
  apply codedExtension_eq_of_dense_trace_zf
    (OrderIso.refl (CodedCondition (conditionSet I))).toOrderEmbedding
    (fullTwoColumnFactorOrderIso j₀ j₁ hd).toOrderEmbedding hM hZF hw hP hP hT
    hId hGraph hO hOT F G
  · intro p hp; exact ⟨p,hp,le_rfl⟩
  · intro q hq
    refine ⟨(fullTwoColumnFactorOrderIso j₀ j₁ hd).symm q,?_,?_⟩
    · change fullTwoColumnFactorOrderIso j₀ j₁ hd ((fullTwoColumnFactorOrderIso j₀ j₁ hd).symm q) ∈ G
      simpa only [OrderIso.apply_symm_apply] using hq
    · change fullTwoColumnFactorOrderIso j₀ j₁ hd ((fullTwoColumnFactorOrderIso j₀ j₁ hd).symm q) ≤ q
      simp only [OrderIso.apply_symm_apply,le_refl]
  · exact hmatch

open WordPairCohenGroundEmbedding SetForcing in
/-- Factoring a generic filter over M preserves the full extension, its reals,
and the complementary filter. -/
theorem exists_fullTwoColumnFactor_same_codedExtension_zf {M I : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (hI : I ∈ M) (hP : conditionSet I ∈ M)
    (hO : forcingOrderTable (P := conditionSet I) ∈ M)
    (j₀ j₁ : ℕ ↪ I) (hd : ColumnsDisjoint j₀ j₁)
    (h₀ : columnIndexFunctionGraph j₀ ∈ M) (h₁ : columnIndexFunctionGraph j₁ ∈ M)
    (F : Order.PFilter (CodedCondition (conditionSet I)))
    (hg : ∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ F, p.val ∈ E) :
    letI := natCohenPreorder
    ∃ G : Order.PFilter (CodedCondition (ZFSet.prod (ZFSet.prod natCohenConditionSet natCohenConditionSet)
        (restrictedConditionSet (twoColumnComplement j₀ j₁)))),
      (∀ p, fullTwoColumnFactorOrderIso j₀ j₁ hd p ∈ G ↔ p ∈ F) ∧
      (∀ E ∈ M, CodedDense (ZFSet.prod (ZFSet.prod natCohenConditionSet natCohenConditionSet)
        (restrictedConditionSet (twoColumnComplement j₀ j₁))) E → ∃ q ∈ G, q.val ∈ E) ∧
      codedExtension M {p | p ∈ genericFilterSet (conditionSet I) F} =
        codedExtension M {q | q ∈ genericFilterSet (ZFSet.prod (ZFSet.prod natCohenConditionSet natCohenConditionSet)
          (restrictedConditionSet (twoColumnComplement j₀ j₁))) G} ∧
      rightFilter G = restrictedPFilter (twoColumnComplement j₀ j₁) F := by
  let := natCohenPreorder
  obtain ⟨G,hmatch,hgeneric⟩ := exists_fullTwoColumnFactor_model_generic_zf hM hZF hw hI hP hO j₀ j₁ hd h₀ h₁ F hg
  exact ⟨G,hmatch,hgeneric,
    fullTwoColumnFactor_codedExtension_eq_zf hM hZF hw hI hP hO j₀ j₁ hd h₀ h₁ F G hmatch,
    rightFilter_fullTwoColumnFactor j₀ j₁ hd F G hmatch⟩


open WordPairCohenGroundEmbedding SetForcing in
@[simp] theorem fullTwoColumnFactor_columns {I : ZFSet.{0}} (j₀ j₁ : ℕ ↪ I)
    (hd : ColumnsDisjoint j₀ j₁) (p : CodedCondition (conditionSet I)) :
    letI := natCohenPreorder
    productConditionEquiv _ _ ((productConditionEquiv _ _ (fullTwoColumnFactorOrderIso j₀ j₁ hd p)).1) =
      (natConditionOrderIso (columnProjection j₀ ((orderEquiv I).symm p)),
       natConditionOrderIso (columnProjection j₁ ((orderEquiv I).symm p))) := by
  let := natCohenPreorder
  obtain ⟨a,rfl⟩ := (orderEquiv I).surjective p
  change productConditionEquiv _ _ ((productConditionEquiv _ _ (productCondition
    (productCondition (natConditionOrderIso (columnProjection j₀ ((orderEquiv I).symm (orderEquiv I a))))
      (natConditionOrderIso (columnProjection j₁ ((orderEquiv I).symm (orderEquiv I a)))))
    (restrictedOrderEquiv _ (((orderEquiv I).symm (orderEquiv I a)).restrict _)))).1) = _
  simp only [productConditionEquiv_productCondition]

open WordPairCohenGroundEmbedding SetForcing in
/-- Exact designated column trace of the actual simultaneous product filter. -/
theorem leftColumn_fullTwoColumnFactor {I : ZFSet.{0}} (j₀ j₁ : ℕ ↪ I)
    (hd : ColumnsDisjoint j₀ j₁)
    (F : Order.PFilter (CodedCondition (conditionSet I)))
    (G : letI := natCohenPreorder; Order.PFilter (CodedCondition
      (ZFSet.prod (ZFSet.prod natCohenConditionSet natCohenConditionSet)
        (restrictedConditionSet (twoColumnComplement j₀ j₁)))))
    (hmatch : letI := natCohenPreorder; ∀ p, fullTwoColumnFactorOrderIso j₀ j₁ hd p ∈ G ↔ p ∈ F)
    (q : Condition ℕ) :
    letI := natCohenPreorder
    natConditionOrderIso q ∈ leftFilter (leftFilter G) ↔
      q ∈ columnPFilter j₀ (originalConditionPFilter F) := by
  let := natCohenPreorder
  rw [mem_leftFilter,mem_columnPFilter_iff]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨r,hgr⟩ := (mem_leftFilter G _).mp hb
    let p := (fullTwoColumnFactorOrderIso j₀ j₁ hd).symm (productCondition (productCondition (natConditionOrderIso q) b) r)
    have hp : p ∈ F := (hmatch p).mp (by simpa only [p,OrderIso.apply_symm_apply] using hgr)
    refine ⟨(orderEquiv I).symm p,?_,?_⟩
    · simpa only [mem_originalConditionPFilter,OrderIso.apply_symm_apply] using hp
    · have he := congrArg (fun x => x.1) (fullTwoColumnFactor_columns j₀ j₁ hd p)
      simp only [p,OrderIso.apply_symm_apply,productConditionEquiv_productCondition] at he
      exact natConditionOrderIso.injective he.symm
  · rintro ⟨p,hp,hq⟩
    let t := fullTwoColumnFactorOrderIso j₀ j₁ hd (orderEquiv I p)
    let l := (productConditionEquiv _ _ t).1
    let r := (productConditionEquiv _ _ t).2
    let b := (productConditionEquiv _ _ l).2
    have he : (productConditionEquiv _ _ l).1 = natConditionOrderIso q := by
      have hx := congrArg (fun x => x.1) (fullTwoColumnFactor_columns j₀ j₁ hd (orderEquiv I p))
      simpa only [OrderIso.symm_apply_apply,hq] using hx
    refine ⟨b,r,?_⟩
    have hl : (productCondition (natConditionOrderIso q) b) = l := by
      rw [← he]
      exact productCondition_equiv l
    rw [hl]
    change productCondition (productConditionEquiv _ _ t).1 (productConditionEquiv _ _ t).2 ∈ G
    rw [productCondition_equiv]
    exact (hmatch _).mpr hp

open WordPairCohenGroundEmbedding SetForcing in
/-- Exact designated column trace of the actual simultaneous product filter. -/
theorem rightColumn_fullTwoColumnFactor {I : ZFSet.{0}} (j₀ j₁ : ℕ ↪ I)
    (hd : ColumnsDisjoint j₀ j₁)
    (F : Order.PFilter (CodedCondition (conditionSet I)))
    (G : letI := natCohenPreorder; Order.PFilter (CodedCondition
      (ZFSet.prod (ZFSet.prod natCohenConditionSet natCohenConditionSet)
        (restrictedConditionSet (twoColumnComplement j₀ j₁)))))
    (hmatch : letI := natCohenPreorder; ∀ p, fullTwoColumnFactorOrderIso j₀ j₁ hd p ∈ G ↔ p ∈ F)
    (q : Condition ℕ) :
    letI := natCohenPreorder
    natConditionOrderIso q ∈ rightFilter (leftFilter G) ↔
      q ∈ columnPFilter j₁ (originalConditionPFilter F) := by
  let := natCohenPreorder
  rw [mem_rightFilter,mem_columnPFilter_iff]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨r,hgr⟩ := (mem_leftFilter G _).mp hb
    let p := (fullTwoColumnFactorOrderIso j₀ j₁ hd).symm (productCondition (productCondition b (natConditionOrderIso q)) r)
    have hp : p ∈ F := (hmatch p).mp (by simpa only [p,OrderIso.apply_symm_apply] using hgr)
    refine ⟨(orderEquiv I).symm p,?_,?_⟩
    · simpa only [mem_originalConditionPFilter,OrderIso.apply_symm_apply] using hp
    · have he := congrArg (fun x => x.2) (fullTwoColumnFactor_columns j₀ j₁ hd p)
      simp only [p,OrderIso.apply_symm_apply,productConditionEquiv_productCondition] at he
      exact natConditionOrderIso.injective he.symm
  · rintro ⟨p,hp,hq⟩
    let t := fullTwoColumnFactorOrderIso j₀ j₁ hd (orderEquiv I p)
    let l := (productConditionEquiv _ _ t).1
    let r := (productConditionEquiv _ _ t).2
    let b := (productConditionEquiv _ _ l).1
    have he : (productConditionEquiv _ _ l).2 = natConditionOrderIso q := by
      have hx := congrArg (fun x => x.2) (fullTwoColumnFactor_columns j₀ j₁ hd (orderEquiv I p))
      simpa only [OrderIso.symm_apply_apply,hq] using hx
    refine ⟨b,r,?_⟩
    have hl : (productCondition b (natConditionOrderIso q)) = l := by
      rw [← he]
      exact productCondition_equiv l
    rw [hl]
    change productCondition (productConditionEquiv _ _ t).1 (productConditionEquiv _ _ t).2 ∈ G
    rw [productCondition_equiv]
    exact (hmatch _).mpr hp

/-- The prechosen even/odd halves satisfy the general disjoint-column contract. -/
theorem columnsDisjoint_halfColumn {I : ZFSet} (j : ℕ ↪ I) :
    ColumnsDisjoint (halfColumn j false) (halfColumn j true) := by
  intro n m h
  exact Set.disjoint_left.mp (halfColumn_disjoint j) ⟨n,rfl⟩ ⟨m,h.symm⟩


end TuringJump.Models.IndexedCohen.Coding
