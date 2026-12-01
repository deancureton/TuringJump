module

public import TuringJump.Models.Satisfaction.StepFormula

/-! Actual joint validity/truth cutoff states and their single finite transition
formula. Internal-model iteration is separate from these external constructions. -/

@[expose] public section
namespace TuringJump.Models.SetSatisfaction
open FirstOrder FirstOrder.Language

noncomputable def stateCode (k : ℕ) (V T : ZFSet) : ZFSet :=
  ZFSet.pair (finiteOrdinal k).value (ZFSet.pair V T)

noncomputable def actualState (B : ZFSet) (k : ℕ) : ZFSet :=
  stateCode k (validityApproxSet k) (truthApproxSet B k)

theorem stateCode_injective {k l : ℕ} {V T W S : ZFSet}
    (h : stateCode k V T = stateCode l W S) : k = l ∧ V = W ∧ T = S := by
  obtain ⟨hk,hs⟩ := ZFSet.pair_inj.mp h
  exact ⟨finiteOrdinal_injective (SetUniverse.ext hk),(ZFSet.pair_inj.mp hs).1,
    (ZFSet.pair_inj.mp hs).2⟩

/-- Literal substitution into the already checked fixed validity-step AST. -/
noncomputable def validityTestFormula {α : Type}
    (ω z a m one two three four B V c : α) : membershipLanguage.Formula α :=
  (validityStepFormula (0 : Fin 13) 1 2 3 4 5 6 7 9 12).relabel
    ![ω,z,a,m,one,two,three,four,B,V,V,z,c]

/-- Literal substitution into the already checked fixed truth-step AST. -/
noncomputable def truthTestFormula {α : Type}
    (ω z a m one two three four B V T g c : α) : membershipLanguage.Formula α :=
  (truthStepFormula (0 : Fin 13) 1 2 3 4 5 6 7 8 9 10 11 12).relabel
    ![ω,z,a,m,one,two,three,four,B,V,T,g,c]

/-- The next validity set retains earlier entries and computes the current code. -/
noncomputable def nextValidityFormula {α : Type}
    (ω z a m one two three four B k V Vnext : α) : membershipLanguage.Formula α :=
  subsetFormula Vnext ω ⊓
    ((memFormula (Sum.inr ()) (Sum.inl ω)).imp
      ((memFormula (Sum.inr ()) (Sum.inl Vnext)).iff
        (memFormula (Sum.inr ()) (Sum.inl V) ⊔
          ((Term.var (Sum.inr ())).equal (Term.var (Sum.inl k)) ⊓
            validityTestFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
              (Sum.inl one) (Sum.inl two) (Sum.inl three) (Sum.inl four)
              (Sum.inl B) (Sum.inl V) (Sum.inr ()))))).iAlls Unit

/-- The next truth set retains earlier entries and computes the current code on
every original finite assignment in the actual supplied collection C. -/
noncomputable def nextTruthFormula {α : Type}
    (ω z a m one two three four B C U k V T Tnext : α) : membershipLanguage.Formula α :=
  subsetFormula Tnext U ⊓
    ((memFormula (Sum.inr (0 : Fin 2)) (Sum.inl ω) ⊓
        memFormula (Sum.inr 1) (Sum.inl C)).imp
      ((selectionFormula (Sum.inl Tnext) (Sum.inr 0) (Sum.inr 1)).iff
        (selectionFormula (Sum.inl T) (Sum.inr 0) (Sum.inr 1) ⊔
          ((Term.var (Sum.inr 0)).equal (Term.var (Sum.inl k)) ⊓
            truthTestFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
              (Sum.inl one) (Sum.inl two) (Sum.inl three) (Sum.inl four)
              (Sum.inl B) (Sum.inl V) (Sum.inl T) (Sum.inr 1) (Sum.inr 0))))).iAlls (Fin 2)

theorem validityTestFormula_correct {α : Type}
    (ω z a m one two three four B V c : α) (v : α → SetUniverse)
    (ha : ActualArithmeticGraphAxioms (v ω) (v z) (v a) (v m))
    (h1 : v one = finiteOrdinal 1) (h2 : v two = finiteOrdinal 2)
    (h3 : v three = finiteOrdinal 3) (h4 : v four = finiteOrdinal 4)
    (code : ℕ) (hc : v c = finiteOrdinal code) :
    (validityTestFormula ω z a m one two three four B V c).Realize v ↔
      validityStep (fun i => (finiteOrdinal i).value ∈ (v V).value) code := by
  rw [validityTestFormula,Formula.realize_relabel,realize_validityStepFormula]
  have hs := realize_validityStepFormula_correct (v ω) (v z) (v a) (v m) ha
    (v B).value (v V).value ∅ code []
  rw [realize_validityStepFormula] at hs
  simpa only [Function.comp_apply,Matrix.cons_val,stepValuation,h1,h2,h3,h4,hc] using hs

theorem truthTestFormula_correct {α : Type}
    (ω z a m one two three four B V T g c : α) (v : α → SetUniverse)
    (ha : ActualArithmeticGraphAxioms (v ω) (v z) (v a) (v m))
    (h1 : v one = finiteOrdinal 1) (h2 : v two = finiteOrdinal 2)
    (h3 : v three = finiteOrdinal 3) (h4 : v four = finiteOrdinal 4)
    (code : ℕ) (hc : v c = finiteOrdinal code) (w : List (v B).value)
    (hg : (v g).value = CodedCollapse.sequenceCode (v B).value w) :
    (truthTestFormula ω z a m one two three four B V T g c).Realize v ↔
      truthStep (v B).value (fun i => (finiteOrdinal i).value ∈ (v V).value)
        (fun i u => ZFSet.pair (finiteOrdinal i).value
          (CodedCollapse.sequenceCode (v B).value u) ∈ (v T).value) code w := by
  rw [truthTestFormula,Formula.realize_relabel]
  have he : v ∘ ![ω,z,a,m,one,two,three,four,B,V,T,g,c] =
      stepValuation (v ω) (v z) (v a) (v m) (v B).value (v V).value (v T).value code w := by
    funext i
    fin_cases i <;> first | rfl | exact h1 | exact h2 | exact h3 | exact h4 | exact hc | exact SetUniverse.ext hg
  rw [he]
  exact realize_truthStepFormula _ _ _ _ ha _ _ _ code w

/-- The external set-level validity transition, with no intended-validity
assumption about the input set V. -/
def NextValidity (k : ℕ) (V Vnext : ZFSet) : Prop :=
  Vnext ⊆ omega.value ∧ ∀ c : ℕ,
    (finiteOrdinal c).value ∈ Vnext ↔
      (finiteOrdinal c).value ∈ V ∨ c = k ∧
        validityStep (fun i => (finiteOrdinal i).value ∈ V) c

/-- The external truth transition on every genuine finite original assignment. -/
def NextTruth (B U : ZFSet) (k : ℕ) (V T Tnext : ZFSet) : Prop :=
  Tnext ⊆ U ∧ ∀ (c : ℕ) (w : List B),
    ZFSet.pair (finiteOrdinal c).value (CodedCollapse.sequenceCode B w) ∈ Tnext ↔
      ZFSet.pair (finiteOrdinal c).value (CodedCollapse.sequenceCode B w) ∈ T ∨ c = k ∧
        truthStep B (fun i => (finiteOrdinal i).value ∈ V)
          (fun i v => ZFSet.pair (finiteOrdinal i).value (CodedCollapse.sequenceCode B v) ∈ T) c w

/-- Exact external meaning of the component validity-transition AST. -/
theorem realize_nextValidityFormula {α : Type}
    (ω z a m one two three four B k V Vnext : α) (v : α → SetUniverse)
    (ha : ActualArithmeticGraphAxioms (v ω) (v z) (v a) (v m))
    (h1 : v one = finiteOrdinal 1) (h2 : v two = finiteOrdinal 2)
    (h3 : v three = finiteOrdinal 3) (h4 : v four = finiteOrdinal 4)
    (n : ℕ) (hk : v k = finiteOrdinal n) :
    (nextValidityFormula ω z a m one two three four B k V Vnext).Realize v ↔
      NextValidity n (v V).value (v Vnext).value := by
  simp only [nextValidityFormula,Formula.realize_inf,realize_subsetFormula,
    Formula.realize_iAlls,Formula.realize_imp,Formula.realize_iff,
    Formula.realize_sup,Formula.realize_equal,realize_memFormula,Term.realize_var,
    Sum.elim_inl,Sum.elim_inr]
  have hω : v ω = omega := (ha.recognize _ _ _ _).1
  rw [hω]
  refine and_congr_right (fun _ => ?_)
  have hs (c : ℕ) :
      (validityTestFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
        (Sum.inl one) (Sum.inl two) (Sum.inl three) (Sum.inl four)
        (Sum.inl B) (Sum.inl V) (Sum.inr ())).Realize
          (Sum.elim v (fun _ : Unit => finiteOrdinal c)) ↔
        validityStep (fun i => (finiteOrdinal i).value ∈ (v V).value) c :=
    validityTestFormula_correct (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
      (Sum.inl one) (Sum.inl two) (Sum.inl three) (Sum.inl four)
      (Sum.inl B) (Sum.inl V) (Sum.inr ()) (Sum.elim v (fun _ => finiteOrdinal c))
      ha h1 h2 h3 h4 c rfl
  constructor
  · intro h c
    have hh := h (fun _ => finiteOrdinal c) (finiteOrdinal_mem_omega c)
    rw [hs c,hk] at hh
    exact hh.trans (or_congr Iff.rfl (and_congr
      ⟨fun h => finiteOrdinal_injective h,congrArg finiteOrdinal⟩ Iff.rfl))
  · intro h b hb
    obtain ⟨c,hc⟩ := (mem_omega_iff (b ())).mp hb
    have hb' : b = fun _ => finiteOrdinal c := by funext u; cases u; exact hc.symm
    rw [hb',hs c,hk]
    exact (h c).trans (or_congr Iff.rfl (and_congr
      ⟨congrArg finiteOrdinal,fun h => finiteOrdinal_injective h⟩ Iff.rfl))

/-- Exact external meaning of the component truth-transition AST. The only
collection hypothesis is the genuine finite-assignment range specification. -/
theorem realize_nextTruthFormula {α : Type}
    (ω z a m one two three four B C U k V T Tnext : α) (v : α → SetUniverse)
    (ha : ActualArithmeticGraphAxioms (v ω) (v z) (v a) (v m))
    (h1 : v one = finiteOrdinal 1) (h2 : v two = finiteOrdinal 2)
    (h3 : v three = finiteOrdinal 3) (h4 : v four = finiteOrdinal 4)
    (hC : ∀ g : ZFSet, g ∈ (v C).value ↔
      ∃ w : List (v B).value, g = CodedCollapse.sequenceCode (v B).value w)
    (n : ℕ) (hk : v k = finiteOrdinal n) :
    (nextTruthFormula ω z a m one two three four B C U k V T Tnext).Realize v ↔
      NextTruth (v B).value (v U).value n (v V).value (v T).value (v Tnext).value := by
  simp only [nextTruthFormula,Formula.realize_inf,realize_subsetFormula,
    Formula.realize_iAlls,Formula.realize_imp,Formula.realize_iff,
    Formula.realize_sup,Formula.realize_equal,realize_memFormula,
    realize_selectionFormula,Term.realize_var,Sum.elim_inl,Sum.elim_inr]
  have hω : v ω = omega := (ha.recognize _ _ _ _).1
  rw [hω]
  refine and_congr_right (fun _ => ?_)
  have hs (c : ℕ) (w : List (v B).value) :
      (truthTestFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
        (Sum.inl one) (Sum.inl two) (Sum.inl three) (Sum.inl four)
        (Sum.inl B) (Sum.inl V) (Sum.inl T) (Sum.inr 1) (Sum.inr (0 : Fin 2))).Realize
          (Sum.elim v ![finiteOrdinal c,⟨CodedCollapse.sequenceCode (v B).value w⟩]) ↔
        truthStep (v B).value (fun i => (finiteOrdinal i).value ∈ (v V).value)
          (fun i u => ZFSet.pair (finiteOrdinal i).value
            (CodedCollapse.sequenceCode (v B).value u) ∈ (v T).value) c w :=
    truthTestFormula_correct (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
      (Sum.inl one) (Sum.inl two) (Sum.inl three) (Sum.inl four)
      (Sum.inl B) (Sum.inl V) (Sum.inl T) (Sum.inr 1) (Sum.inr 0)
      (Sum.elim v ![finiteOrdinal c,⟨CodedCollapse.sequenceCode (v B).value w⟩])
      ha h1 h2 h3 h4 c rfl w rfl
  constructor
  · intro h c w
    have hh := h ![finiteOrdinal c,⟨CodedCollapse.sequenceCode (v B).value w⟩]
      ⟨finiteOrdinal_mem_omega c,(hC _).mpr ⟨w,rfl⟩⟩
    simp only [Matrix.cons_val] at hh
    rw [hs c w,hk] at hh
    exact hh.trans (or_congr Iff.rfl (and_congr
      ⟨fun h => finiteOrdinal_injective h,congrArg finiteOrdinal⟩ Iff.rfl))
  · intro h b hb
    obtain ⟨c,hc⟩ := (mem_omega_iff (b 0)).mp hb.1
    obtain ⟨w,hw⟩ := (hC (b 1).value).mp hb.2
    have hb' : b = ![finiteOrdinal c,⟨CodedCollapse.sequenceCode (v B).value w⟩] := by
      funext i
      fin_cases i
      · exact hc.symm
      · exact SetUniverse.ext hw
    rw [hb',hs c w,hk]
    exact (h c w).trans (or_congr Iff.rfl (and_congr
      ⟨congrArg finiteOrdinal,fun h => finiteOrdinal_injective h⟩ Iff.rfl))

private theorem validityApprox_succ_iff (k c : ℕ) :
    validityApprox (k+1) c ↔ validityApprox k c ∨ c = k ∧ validityStep (validityApprox k) c := by
  rw [validityApprox]
  constructor
  · rintro (⟨_,hv⟩ | h)
    · exact Or.inl hv
    · exact Or.inr h
  · rintro (hv | h)
    · exact Or.inl ⟨((validityApprox_iff k c).mp hv).1,hv⟩
    · exact Or.inr h

private theorem truthApprox_succ_iff (B : ZFSet) (k c : ℕ) (w : List B) :
    truthApprox B (k+1) c w ↔ truthApprox B k c w ∨
      c = k ∧ truthStep B (validityApprox k) (truthApprox B k) c w := by
  rw [truthApprox]
  constructor
  · rintro (⟨_,ht⟩ | h)
    · exact Or.inl ht
    · exact Or.inr h
  · rintro (ht | h)
    · exact Or.inl ⟨((truthApprox_iff B k c w).mp ht).1,ht⟩
    · exact Or.inr h

/-- Genuine finite approximations have the stated validity transition. -/
theorem actualState_nextValidity (k : ℕ) : NextValidity k (validityApproxSet k) (validityApproxSet (k+1)) := by
  refine ⟨realSet_subset_omega _,?_⟩
  intro c
  simp only [validityApproxSet,finiteOrdinal_mem_realSet]
  exact validityApprox_succ_iff k c

/-- Genuine finite approximations have the stated truth transition whenever C
is the actual collection of all original finite assignments. -/
theorem actualState_nextTruth (B C : ZFSet)
    (hC : ∀ g : ZFSet, g ∈ C ↔ ∃ w : List B, g = CodedCollapse.sequenceCode B w)
    (k : ℕ) : NextTruth B (ZFSet.prod omega.value C) k
      (validityApproxSet k) (truthApproxSet B k) (truthApproxSet B (k+1)) := by
  constructor
  · intro z hz
    obtain ⟨⟨⟨c,w⟩,ht⟩,rfl⟩ := ZFSet.mem_range.mp hz
    exact ZFSet.mem_prod.mpr ⟨_,finiteOrdinal_mem_omega c,_,(hC _).mpr ⟨w,rfl⟩,rfl⟩
  · intro c w
    simp only [pair_mem_truthApproxSet_iff,validityApproxSet,finiteOrdinal_mem_realSet]
    exact truthApprox_succ_iff B k c w

/-- Decode the actual nested Kuratowski-pair state, with its intermediate pair
constructed by the literal finite membership formula. -/
noncomputable def stateComponentsFormula {α : Type} (s k V T : α) : membershipLanguage.Formula α :=
  (pairObjectFormula (Sum.inl V) (Sum.inl T) (Sum.inr ()) ⊓
    pairObjectFormula (Sum.inl k) (Sum.inr ()) (Sum.inl s)).iExs Unit

theorem realize_stateComponentsFormula {α : Type} (s k V T : α) (v : α → SetUniverse) :
    (stateComponentsFormula s k V T).Realize v ↔
      (v s).value = ZFSet.pair (v k).value (ZFSet.pair (v V).value (v T).value) := by
  simp only [stateComponentsFormula,Formula.realize_iExs,Formula.realize_inf,
    realize_pairObjectFormula,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨b,hb,hs⟩
    simpa only [hb] using hs
  · intro h
    exact ⟨fun _ => ⟨ZFSet.pair (v V).value (v T).value⟩,rfl,h⟩

/-- One fixed finite transition AST for the actual joint cutoff state.
Free parameters are omega, zero, addition, multiplication, tags1--4, B, C, U,
input state and output state, in that order. -/
noncomputable def stateNextFormula {α : Type}
    (ω z a m one two three four B C U input output : α) : membershipLanguage.Formula α :=
  (stateComponentsFormula (Sum.inl input) (Sum.inr (0 : Fin 6)) (Sum.inr 1) (Sum.inr 2) ⊓
    (stateComponentsFormula (Sum.inl output) (Sum.inr 3) (Sum.inr 4) (Sum.inr 5) ⊓
      (memFormula (Sum.inr 0) (Sum.inl ω) ⊓
        (memFormula (Sum.inr 3) (Sum.inl ω) ⊓
          (setSuccessorFormula (Sum.inr 0) (Sum.inr 3) ⊓
            (nextValidityFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
              (Sum.inl one) (Sum.inl two) (Sum.inl three) (Sum.inl four)
              (Sum.inl B) (Sum.inr 0) (Sum.inr 1) (Sum.inr 4) ⊓
             nextTruthFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
              (Sum.inl one) (Sum.inl two) (Sum.inl three) (Sum.inl four)
              (Sum.inl B) (Sum.inl C) (Sum.inl U)
              (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 5))))))).iExs (Fin 6)

/-- Exact external set meaning of the joint finite transition formula. Only
standard arithmetic data and the actual finite-assignment collection are needed. -/
theorem realize_stateNextFormula {α : Type}
    (ω z a m one two three four B C U input output : α) (v : α → SetUniverse)
    (ha : ActualArithmeticGraphAxioms (v ω) (v z) (v a) (v m))
    (h1 : v one = finiteOrdinal 1) (h2 : v two = finiteOrdinal 2)
    (h3 : v three = finiteOrdinal 3) (h4 : v four = finiteOrdinal 4)
    (hC : ∀ g : ZFSet, g ∈ (v C).value ↔
      ∃ w : List (v B).value, g = CodedCollapse.sequenceCode (v B).value w) :
    (stateNextFormula ω z a m one two three four B C U input output).Realize v ↔
      ∃ (k : ℕ) (V T Vnext Tnext : ZFSet),
        (v input).value = stateCode k V T ∧
        (v output).value = stateCode (k+1) Vnext Tnext ∧
        NextValidity k V Vnext ∧ NextTruth (v B).value (v U).value k V T Tnext := by
  simp only [stateNextFormula,Formula.realize_iExs,Formula.realize_inf,
    realize_stateComponentsFormula,realize_memFormula,realize_setSuccessorFormula,
    Sum.elim_inl,Sum.elim_inr]
  have hω : v ω = omega := (ha.recognize _ _ _ _).1
  rw [hω]
  have hV (b : Fin 6 → SetUniverse) (k : ℕ) (hk : b 0 = finiteOrdinal k) :
      (nextValidityFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
        (Sum.inl one) (Sum.inl two) (Sum.inl three) (Sum.inl four)
        (Sum.inl B) (Sum.inr (0 : Fin 6)) (Sum.inr 1) (Sum.inr 4)).Realize (Sum.elim v b) ↔
          NextValidity k (b 1).value (b 4).value :=
    realize_nextValidityFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
      (Sum.inl one) (Sum.inl two) (Sum.inl three) (Sum.inl four)
      (Sum.inl B) (Sum.inr 0) (Sum.inr 1) (Sum.inr 4) (Sum.elim v b) ha h1 h2 h3 h4 k hk
  have hT (b : Fin 6 → SetUniverse) (k : ℕ) (hk : b 0 = finiteOrdinal k) :
      (nextTruthFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
        (Sum.inl one) (Sum.inl two) (Sum.inl three) (Sum.inl four)
        (Sum.inl B) (Sum.inl C) (Sum.inl U) (Sum.inr (0 : Fin 6))
        (Sum.inr 1) (Sum.inr 2) (Sum.inr 5)).Realize (Sum.elim v b) ↔
          NextTruth (v B).value (v U).value k (b 1).value (b 2).value (b 5).value :=
    realize_nextTruthFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
      (Sum.inl one) (Sum.inl two) (Sum.inl three) (Sum.inl four)
      (Sum.inl B) (Sum.inl C) (Sum.inl U) (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 5) (Sum.elim v b) ha h1 h2 h3 h4 hC k hk
  constructor
  · rintro ⟨b,hin,hout,hk,hk',hs,hvalid,htruth⟩
    obtain ⟨k,hk⟩ := (mem_omega_iff (b 0)).mp hk
    obtain ⟨k',hk'⟩ := (mem_omega_iff (b 3)).mp hk'
    have hsucc : k' = k+1 := (setSuccessor_finiteOrdinal_iff k k').mp
      (by rwa [← hk,← hk'] at hs)
    refine ⟨k,(b 1).value,(b 2).value,(b 4).value,(b 5).value,?_,?_,
      (hV b k hk.symm).mp hvalid,(hT b k hk.symm).mp htruth⟩
    · simpa only [stateCode,← hk] using hin
    · simpa only [stateCode,← hsucc,← hk'] using hout
  · rintro ⟨k,V,T,Vnext,Tnext,hin,hout,hvalid,htruth⟩
    let b : Fin 6 → SetUniverse :=
      ![finiteOrdinal k,⟨V⟩,⟨T⟩,finiteOrdinal (k+1),⟨Vnext⟩,⟨Tnext⟩]
    refine ⟨b,hin,hout,finiteOrdinal_mem_omega k,finiteOrdinal_mem_omega (k+1),
      setSuccessor_finiteOrdinal k,(hV b k rfl).mpr hvalid,(hT b k rfl).mpr htruth⟩


/-- The component validity transition determines its output set uniquely. -/
theorem nextValidity_unique {k : ℕ} {V V1 V2 : ZFSet}
    (h1 : NextValidity k V V1) (h2 : NextValidity k V V2) : V1 = V2 := by
  apply setTrace_injective_on h1.1 h2.1
  ext c
  exact (h1.2 c).trans (h2.2 c).symm

/-- The actual assignment bound prevents hidden graph junk; the truth transition
therefore determines its entire output set, not merely its evaluated entries. -/
theorem nextTruth_unique {B C : ZFSet}
    (hC : ∀ g : ZFSet, g ∈ C ↔ ∃ w : List B, g = CodedCollapse.sequenceCode B w)
    {k : ℕ} {V T T1 T2 : ZFSet}
    (h1 : NextTruth B (ZFSet.prod omega.value C) k V T T1)
    (h2 : NextTruth B (ZFSet.prod omega.value C) k V T T2) : T1 = T2 := by
  have H {S R : ZFSet}
      (hs : NextTruth B (ZFSet.prod omega.value C) k V T S)
      (hr : NextTruth B (ZFSet.prod omega.value C) k V T R) : S ⊆ R := by
    intro q hq
    obtain ⟨x,hx,g,hg,rfl⟩ := ZFSet.mem_prod.mp (hs.1 hq)
    obtain ⟨c,hc⟩ := (mem_omega_iff ⟨x⟩).mp hx
    obtain ⟨w,rfl⟩ := (hC g).mp hg
    have he : (finiteOrdinal c).value = x := congrArg SetUniverse.value hc
    rw [← he] at hq ⊢
    exact (hr.2 c w).mpr ((hs.2 c w).mp hq)
  exact subset_antisymm (H h1 h2) (H h2 h1)

/-- The exact set relation expressed by the fixed transition AST. -/
def StateTransition (B U input output : ZFSet) : Prop :=
  ∃ (k : ℕ) (V T Vnext Tnext : ZFSet), input = stateCode k V T ∧
    output = stateCode (k+1) Vnext Tnext ∧ NextValidity k V Vnext ∧ NextTruth B U k V T Tnext

/-- The fixed joint state transition is functional on its genuine bounded
carrier. No correctness invariant on the input V/T sets is required. -/
theorem stateTransition_unique {B C input output1 output2 : ZFSet}
    (hC : ∀ g : ZFSet, g ∈ C ↔ ∃ w : List B, g = CodedCollapse.sequenceCode B w)
    (h1 : StateTransition B (ZFSet.prod omega.value C) input output1)
    (h2 : StateTransition B (ZFSet.prod omega.value C) input output2) : output1 = output2 := by
  obtain ⟨k,V,T,V1,T1,hin1,hout1,hV1,hT1⟩ := h1
  obtain ⟨l,W,S,V2,T2,hin2,hout2,hV2,hT2⟩ := h2
  obtain ⟨rfl,rfl,rfl⟩ := stateCode_injective (hin1.symm.trans hin2)
  have hv := nextValidity_unique hV1 hV2
  have ht := nextTruth_unique hC hT1 hT2
  rw [hv,ht] at hout1
  exact hout1.trans hout2.symm

/-- The initial recursion state is a concrete finite pair of empty sets. -/
theorem actualState_zero (B : ZFSet) : actualState B 0 = stateCode 0 ∅ ∅ := by
  have hv : validityApproxSet 0 = ∅ := by
    ext x
    simp [validityApproxSet,realSet,validityApprox]
  have ht : truthApproxSet B 0 = ∅ := by
    ext x
    simp only [truthApproxSet,ZFSet.notMem_empty,iff_false]
    rintro h
    obtain ⟨p,_⟩ := ZFSet.mem_range.mp h
    exact p.property
  simp only [actualState,hv,ht]

end TuringJump.Models.SetSatisfaction
