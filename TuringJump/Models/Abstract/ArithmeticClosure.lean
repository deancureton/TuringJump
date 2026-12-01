module

public import TuringJump.Models.Abstract.PrimitiveCompleteness
public import TuringJump.Coding.Primitive.Reduction

/-! Native real traces in arbitrary represented standard membership models.
The internal witnesses are constructed from literal finite separation instances. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models
open FirstOrder FirstOrder.Language Coding.MembershipSyntax

/-- An internal subset of the represented omega. -/
def modelReal (R : ℕ → ℕ → Prop) (ω X : ℕ) : Prop := ∀ u, R u X → R u ω

/-- The original external set read along the given numeral embedding. -/
def modelTrace (R : ℕ → ℕ → Prop) (f : ℕ → ℕ) (X : ℕ) : Set ℕ := {n | R (f n) X}

/-- A finite membership formula for even/odd join. Every arithmetic witness is numeric. -/
noncomputable def joinTraceFormula {α : Type} (ω A Y Z x : α) :
    membershipLanguage.Formula α :=
  ((memFormula (Sum.inr ()) (Sum.inl ω) ⊓
    (ternarySelectionFormula (Sum.inl A) (Sum.inr ()) (Sum.inr ()) (Sum.inl x) ⊓
      memFormula (Sum.inr ()) (Sum.inl Y))).iExs Unit) ⊔
  (((memFormula (Sum.inr 0) (Sum.inl ω) ⊓ memFormula (Sum.inr 1) (Sum.inl ω)) ⊓
    (ternarySelectionFormula (Sum.inl A) (Sum.inr 0) (Sum.inr 0) (Sum.inr 1) ⊓
      (setSuccessorFormula (Sum.inr 1) (Sum.inl x) ⊓
       memFormula (Sum.inr 0) (Sum.inl Z)))).iExs (Fin 2))

def convergenceTerm : OrderLanguage.ComputationTerm (Fin 1) (Fin 4) :=
  .unary 0 (.pair (.pair (.pair (.var 0) (.var 1)) (.var 2)) (.var 3))

/-- Fixed convergence verifier, with actual guarded numeric tuple nodes supplied
by the computation-term compiler. -/
noncomputable def convergenceValueFormula {α : Type} (ω z A M Y e n fuel value out : α) :
    membershipLanguage.Formula α :=
  (OrderLanguage.ComputationTerm.graph z
    (fun _ : Fin 1 => intrinsicEvaluationWithArithmeticFormula Coding.PrimitiveCode.convergenceCheckCode
      (Sum.inl ω) (Sum.inl z) (Sum.inl A) (Sum.inl M) (Sum.inl Y) (Sum.inr 0) (Sum.inr 1))
    (numericPairingFormula (Sum.inl ω) (Sum.inl z) (Sum.inl A) (Sum.inl M)
      (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)) convergenceTerm).relabel
        (Sum.elim id (Sum.elim ![e,n,fuel,value] (fun _ => out)))

/-- Existential finite fuel for the fixed convergence verifier. -/
noncomputable def convergenceFuelFormula {α : Type} (ω z A M Y e n value one : α) :
    membershipLanguage.Formula α :=
  (memFormula (Sum.inr ()) (Sum.inl ω) ⊓
    convergenceValueFormula (Sum.inl ω) (Sum.inl z) (Sum.inl A) (Sum.inl M)
      (Sum.inl Y) (Sum.inl e) (Sum.inl n) (Sum.inr ()) (Sum.inl value) (Sum.inl one)).iExs Unit

/-- Diagonal convergence with quantified numeric output. -/
noncomputable def jumpTraceFormula {α : Type} (ω z A M Y n one : α) :
    membershipLanguage.Formula α :=
  (memFormula (Sum.inr ()) (Sum.inl ω) ⊓
    convergenceFuelFormula (Sum.inl ω) (Sum.inl z) (Sum.inl A) (Sum.inl M)
      (Sum.inl Y) (Sum.inl n) (Sum.inl n) (Sum.inr ()) (Sum.inl one)).iExs Unit

section
-- Membership interpretations on this fixed carrier are intentionally arbitrary.
set_option linter.concreteInstances false
variable [membershipLanguage.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ b : Fin 2 → ℕ,
      Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ R (b 0) (b 1))
include hR

/-- Extract the actual finite separation instance from the original full theory. -/
theorem model_separation_instance (hmodel : ℕ ⊨ membershipTheory) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n+1) ⊕ Unit)) (w : Fin (n+1) → ℕ) :
    ∃ X, ∀ u, R u X ↔ R u (w 0) ∧ phi.Realize (Sum.elim w (fun _ => u)) := by
  rw [Theory.model_iff] at hmodel
  have hs := hmodel _
    (Or.inl ⟨MembershipSchemaIndex.separation n phi,rfl⟩)
  simp only [membershipSchemaSentence,Sentence.Realize,Formula.realize_iAlls,
    Formula.realize_relabel] at hs
  have hh := hs w
  simp only [separationFormula,Formula.realize_iExs,Formula.realize_iAlls,
    Formula.realize_iff,Formula.realize_inf,Models.memFormula_semantics hR,
    Formula.realize_relabel] at hh
  obtain ⟨X,hX⟩ := hh
  refine ⟨X (),fun u => ?_⟩
  have hu := hX (fun _ => u)
  simp only [Function.comp_def,Sum.elim_inl,Sum.elim_inr] at hu
  have he : (fun x => Sum.elim (Sum.elim (fun x => w x) X) (fun _ : Unit => u)
      (Sum.elim (fun x => Sum.inl (Sum.inl x)) (fun _ : Unit => Sum.inr ()) x)) =
      Sum.elim w (fun _ : Unit => u) := by
    funext i
    cases i <;> rfl
  rw [he] at hu
  exact hu

omit hR [membershipLanguage.Structure ℕ] in
private theorem mem_setJoin_iff (Y Z : Set ℕ) (n : ℕ) :
    n ∈ setJoin Y Z ↔ (∃ a, n = a+a ∧ a ∈ Y) ∨ (∃ a, n = a+a+1 ∧ a ∈ Z) := by
  have hd := Nat.bodd_add_div2 n
  cases hb : n.bodd <;> simp only [hb,Bool.toNat_false,Bool.toNat_true] at hd
  · have hn : n = n.div2+n.div2 := by omega
    simp only [setJoin,Set.mem_ofPred_eq,hb,Bool.cond_false]
    constructor
    · intro h; exact Or.inl ⟨_,hn,h⟩
    · rintro (⟨a,ha,h⟩ | ⟨a,ha,h⟩)
      · have : a = n.div2 := by omega
        simpa only [this] using h
      · omega
  · have hn : n = n.div2+n.div2+1 := by omega
    simp only [setJoin,Set.mem_ofPred_eq,hb,Bool.cond_true]
    constructor
    · intro h; exact Or.inr ⟨_,hn,h⟩
    · rintro (⟨a,ha,h⟩ | ⟨a,ha,h⟩)
      · omega
      · have : a = n.div2 := by omega
        simpa only [this] using h

/-- The finite join formula reads exactly the native binary join on numerals. -/
theorem joinTraceFormula_numeral {α : Type} (ω z A Y Z x : α) (w : α → ℕ)
    {f : ℕ → ℕ} (h : StandardOmegaWitness R (w ω) (w z) f)
    (hExt : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
    (ha : ∀ a b k, TernarySelectionR R (w A) (f a) (f b) (f k) ↔ k = a+b)
    (n : ℕ) (hx : w x = f n) :
    (joinTraceFormula ω A Y Z x).Realize w ↔
      n ∈ setJoin (modelTrace R f (w Y)) (modelTrace R f (w Z)) := by
  simp only [joinTraceFormula,Formula.realize_sup,Formula.realize_iExs,
    Formula.realize_inf,Models.memFormula_semantics hR,
    ternarySelectionFormula_model R hR,successorFormula_model R hR,Sum.elim_inl,Sum.elim_inr]
  rw [mem_setJoin_iff]
  constructor
  · rintro (⟨b,hb,hadd,hY⟩ | ⟨b,⟨hb0,hb1⟩,hadd,hs,hZ⟩)
    · obtain ⟨a,he⟩ := (h.2.2.2.2.2 _).mp hb
      exact Or.inl ⟨a,(ha a a n).mp (by simpa [he,hx] using hadd),by simpa only [modelTrace,Set.mem_ofPred_eq,he] using hY⟩
    · obtain ⟨a,he⟩ := (h.2.2.2.2.2 _).mp hb0
      obtain ⟨b',he'⟩ := (h.2.2.2.2.2 _).mp hb1
      have hab := (ha a a b').mp (by simpa [he,he'] using hadd)
      have hs' : n = b'+1 := (h.successor_iff R hR hExt b' n).mp
        ((successorFormula_model R hR (0 : Fin 2) 1 ![f b',f n]).mpr
          (by simpa [he',hx] using hs))
      exact Or.inr ⟨a,by omega,by simpa only [modelTrace,Set.mem_ofPred_eq,he] using hZ⟩
  · rintro (⟨a,hn,hY⟩ | ⟨a,hn,hZ⟩)
    · refine Or.inl ⟨fun _ => f a,(h.2.2.2.2.2 _).mpr ⟨a,rfl⟩,?_,hY⟩
      simpa [hx] using (ha a a n).mpr hn
    · refine Or.inr ⟨![f a,f (a+a)],⟨(h.2.2.2.2.2 _).mpr ⟨a,rfl⟩,
        (h.2.2.2.2.2 _).mpr ⟨a+a,rfl⟩⟩,(ha a a (a+a)).mpr rfl,?_,hZ⟩
      have hs := (successorFormula_model R hR (0 : Fin 2) 1 ![f (a+a),f n]).mp
        ((h.successor_iff R hR hExt (a+a) n).mpr hn)
      simpa [hx] using hs

/-- Exact verifier semantics, derived from the constructed all-program graphs. -/
theorem convergenceValueFormula_numeral (hmodel : ℕ ⊨ membershipTheory)
    {α : Type} (ω z A M Y e n fuel value out : α) (w : α → ℕ)
    {f : ℕ → ℕ} (h : StandardOmegaWitness R (w ω) (w z) f)
    (hExt : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
    (hLiteral : (arithmeticGraphAxiomsFormula ω z A M).Realize w)
    (i j k v o : ℕ) (he : w e = f i) (hn : w n = f j)
    (hk : w fuel = f k) (hv : w value = f v) (ho : w out = f o) :
    (convergenceValueFormula ω z A M Y e n fuel value out).Realize w ↔
      o = Coding.PrimitiveCode.eval (characteristic (modelTrace R f (w Y)))
        Coding.PrimitiveCode.convergenceCheckCode (Nat.pair (Nat.pair (Nat.pair i j) k) v) := by
  let F : Fin 1 → ℕ → ℕ := fun _ => Coding.PrimitiveCode.eval
    (characteristic (modelTrace R f (w Y))) Coding.PrimitiveCode.convergenceCheckCode
  have hops : ∀ (t : Fin 1) (b : Fin 2 → ℕ),
      (intrinsicEvaluationWithArithmeticFormula Coding.PrimitiveCode.convergenceCheckCode
        (Sum.inl ω) (Sum.inl z) (Sum.inl A) (Sum.inl M) (Sum.inl Y)
        (Sum.inr 0) (Sum.inr 1)).Realize (Sum.elim w b) ↔
      ∃ a : Fin 2 → ℕ, (∀ l, b l = f (a l)) ∧ a 1 = F t (a 0) := by
    intro t b
    rw [intrinsicEvaluationWithArithmetic_iff R hR hmodel Coding.PrimitiveCode.convergenceCheckCode
      (Sum.inl ω) (Sum.inl z) (Sum.inl A) (Sum.inl M) (Sum.inl Y)
      (Sum.inr 0) (Sum.inr 1) (Sum.elim w b) h hExt
      ((arithmeticGraphAxioms_context R hR ω z A M Sum.inl (Sum.elim w b)).mp hLiteral)]
    constructor
    · rintro ⟨a,c,ha,hc,hh⟩
      exact ⟨![a,c],by intro l; fin_cases l <;> assumption,hh⟩
    · rintro ⟨a,ha,hh⟩
      exact ⟨a 0,a 1,ha 0,ha 1,hh⟩
  have hw : w ∘ Sum.elim id (Sum.elim ![e,n,fuel,value] (fun _ : Unit => out)) =
      Sum.elim w (Sum.elim (f ∘ ![i,j,k,v]) (fun _ => f o)) := by
    funext t
    rcases t with t | (t | t)
    · rfl
    · fin_cases t <;> assumption
    · exact ho
  rw [convergenceValueFormula,Formula.realize_relabel,hw]
  rw [OrderLanguage.ComputationTerm.realize_graph_on z _ _ w f h.2.2.2.1 h.2.2.1.symm F
    Nat.pair hops (numericPairingFormula_model R hR ω z A M w h hExt hLiteral)
    convergenceTerm ![i,j,k,v] (f o)]
  exact h.2.2.2.1.eq_iff.trans (by simp [convergenceTerm,F,OrderLanguage.ComputationTerm.eval])

omit hR [membershipLanguage.Structure ℕ] in
private theorem exists_convergenceCheck_iff (Y : Set ℕ) (e n v : ℕ) :
    (∃ fuel, Coding.PrimitiveCode.eval (characteristic Y) Coding.PrimitiveCode.convergenceCheckCode
      (Nat.pair (Nat.pair (Nat.pair e n) fuel) v) = 1) ↔
      v ∈ RelativeCode.evalNat (TuringJump.oracle Y) e n := by
  change (∃ fuel, Coding.PrimitiveCode.eval (characteristic Y) Coding.PrimitiveCode.convergenceCheckCode
    (Nat.pair (Nat.pair (Nat.pair e n) fuel) v) = 1) ↔
    v ∈ RelativeCode.evalNat (fun k => Part.some (characteristic Y k)) e n
  simp only [Coding.PrimitiveCode.eval_convergenceCheckCode]
  constructor
  · rintro ⟨fuel,hf⟩
    simpa only [Nat.unpair_pair,TuringJump.oracle] using RelativeCode.evalApprox_sound (characteristic Y)
      (Option.mem_def.mpr hf)
  · intro hv
    obtain ⟨fuel,hf⟩ := RelativeCode.evalApprox_complete (characteristic Y)
      (p := Nat.pair e n) (by simpa only [Nat.unpair_pair,TuringJump.oracle] using hv)
    exact ⟨fuel,Option.mem_def.mp hf⟩

/-- Quantified fuel means actual convergence in the original native oracle. -/
theorem convergenceFuelFormula_numeral (hmodel : ℕ ⊨ membershipTheory)
    {α : Type} (ω z A M Y e n value one : α) (w : α → ℕ)
    {f : ℕ → ℕ} (h : StandardOmegaWitness R (w ω) (w z) f)
    (hExt : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
    (hLiteral : (arithmeticGraphAxiomsFormula ω z A M).Realize w)
    (i j v : ℕ) (he : w e = f i) (hn : w n = f j)
    (hv : w value = f v) (ho : w one = f 1) :
    (convergenceFuelFormula ω z A M Y e n value one).Realize w ↔
      v ∈ RelativeCode.evalNat (TuringJump.oracle (modelTrace R f (w Y))) i j := by
  rw [← exists_convergenceCheck_iff]
  simp only [convergenceFuelFormula,Formula.realize_iExs,Formula.realize_inf,
    Models.memFormula_semantics hR,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨b,hb,hc⟩
    obtain ⟨k,hk⟩ := (h.2.2.2.2.2 _).mp hb
    have hc' := (convergenceValueFormula_numeral R hR hmodel
      (Sum.inl ω) (Sum.inl z) (Sum.inl A) (Sum.inl M) (Sum.inl Y)
      (Sum.inl e) (Sum.inl n) (Sum.inr ()) (Sum.inl value) (Sum.inl one)
      (Sum.elim w b) h hExt
      ((arithmeticGraphAxioms_context R hR ω z A M Sum.inl (Sum.elim w b)).mp hLiteral)
      i j k v 1 he hn hk.symm hv ho).mp hc
    exact ⟨k,hc'.symm⟩
  · rintro ⟨k,hk⟩
    refine ⟨fun _ => f k,(h.2.2.2.2.2 _).mpr ⟨k,rfl⟩,?_⟩
    exact (convergenceValueFormula_numeral R hR hmodel
      (Sum.inl ω) (Sum.inl z) (Sum.inl A) (Sum.inl M) (Sum.inl Y)
      (Sum.inl e) (Sum.inl n) (Sum.inr ()) (Sum.inl value) (Sum.inl one)
      (Sum.elim w (fun _ => f k)) h hExt
      ((arithmeticGraphAxioms_context R hR ω z A M Sum.inl (Sum.elim w (fun _ => f k))).mp hLiteral)
      i j k v 1 he hn rfl hv ho).mpr hk.symm

/-- The finite jump formula means exactly the native jump of the original trace. -/
theorem jumpTraceFormula_numeral (hmodel : ℕ ⊨ membershipTheory)
    {α : Type} (ω z A M Y n one : α) (w : α → ℕ)
    {f : ℕ → ℕ} (h : StandardOmegaWitness R (w ω) (w z) f)
    (hExt : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
    (hLiteral : (arithmeticGraphAxiomsFormula ω z A M).Realize w)
    (j : ℕ) (hn : w n = f j) (ho : w one = f 1) :
    (jumpTraceFormula ω z A M Y n one).Realize w ↔
      j ∈ setJump (modelTrace R f (w Y)) := by
  simp only [jumpTraceFormula,Formula.realize_iExs,Formula.realize_inf,
    Models.memFormula_semantics hR,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨b,hb,hc⟩
    obtain ⟨v,hv⟩ := (h.2.2.2.2.2 _).mp hb
    exact ((convergenceFuelFormula_numeral R hR hmodel
      (Sum.inl ω) (Sum.inl z) (Sum.inl A) (Sum.inl M) (Sum.inl Y)
      (Sum.inl n) (Sum.inl n) (Sum.inr ()) (Sum.inl one) (Sum.elim w b) h hExt
      ((arithmeticGraphAxioms_context R hR ω z A M Sum.inl (Sum.elim w b)).mp hLiteral)
      j j v hn hn hv.symm ho).mp hc).1
  · intro hj
    obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp hj
    refine ⟨fun _ => f v,(h.2.2.2.2.2 _).mpr ⟨v,rfl⟩,?_⟩
    exact (convergenceFuelFormula_numeral R hR hmodel
      (Sum.inl ω) (Sum.inl z) (Sum.inl A) (Sum.inl M) (Sum.inl Y)
      (Sum.inl n) (Sum.inl n) (Sum.inr ()) (Sum.inl one)
      (Sum.elim w (fun _ => f v)) h hExt
      ((arithmeticGraphAxioms_context R hR ω z A M Sum.inl (Sum.elim w (fun _ => f v))).mp hLiteral)
      j j v hn hn rfl ho).mpr hv

/-- Literal arithmetic and separation construct a witness for the native join
of any two traces in an arbitrary standard full model. -/
theorem exists_modelReal_setJoin (hmodel : ℕ ⊨ membershipTheory)
    (ω z A M Y Z : ℕ) {f : ℕ → ℕ}
    (h : StandardOmegaWitness R ω z f)
    (hExt : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
    (hLiteral : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,A,M]) :
    ∃ X, modelReal R ω X ∧ modelTrace R f X =
      setJoin (modelTrace R f Y) (modelTrace R f Z) := by
  let w : Fin 6 → ℕ := ![ω,z,A,M,Y,Z]
  let phi : membershipLanguage.Formula (Fin 6 ⊕ Unit) :=
    joinTraceFormula (Sum.inl 0) (Sum.inl 2) (Sum.inl 4) (Sum.inl 5) (Sum.inr ())
  obtain ⟨X,hX⟩ := model_separation_instance R hR hmodel phi w
  obtain ⟨ha,_⟩ := arithmeticGraphAxioms_model R hR (0 : Fin 4) 1 2 3 ![ω,z,A,M] h hLiteral
  refine ⟨X,fun u hu => ((hX u).mp hu).1,?_⟩
  ext n
  change R (f n) X ↔ _
  rw [hX]
  have hj := joinTraceFormula_numeral R hR (Sum.inl (0 : Fin 6)) (Sum.inl 1)
    (Sum.inl 2) (Sum.inl 4) (Sum.inl 5) (Sum.inr ())
    (Sum.elim w (fun _ => f n)) h hExt ha n rfl
  exact (and_iff_right ((h.2.2.2.2.2 _).mpr ⟨n,rfl⟩)).trans hj

/-- Native jump closure in any represented standard full membership model. -/
theorem exists_modelReal_setJump (hmodel : ℕ ⊨ membershipTheory)
    (ω z A M Y : ℕ) {f : ℕ → ℕ}
    (h : StandardOmegaWitness R ω z f)
    (hExt : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
    (hLiteral : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,A,M]) :
    ∃ X, modelReal R ω X ∧ modelTrace R f X = setJump (modelTrace R f Y) := by
  let w : Fin 6 → ℕ := ![ω,z,A,M,Y,f 1]
  let phi : membershipLanguage.Formula (Fin 6 ⊕ Unit) :=
    jumpTraceFormula (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (Sum.inl 3)
      (Sum.inl 4) (Sum.inr ()) (Sum.inl 5)
  obtain ⟨X,hX⟩ := model_separation_instance R hR hmodel phi w
  refine ⟨X,fun u hu => ((hX u).mp hu).1,?_⟩
  ext n
  change R (f n) X ↔ _
  rw [hX]
  have hw : (Sum.elim w (fun _ : Unit => f n)) ∘
      ![Sum.inl (0 : Fin 6),Sum.inl 1,Sum.inl 2,Sum.inl 3] = ![ω,z,A,M] := by
    funext i
    fin_cases i <;> rfl
  have hl := (arithmeticGraphAxioms_context R hR (0 : Fin 4) 1 2 3
    ![Sum.inl (0 : Fin 6),Sum.inl 1,Sum.inl 2,Sum.inl 3]
    (Sum.elim w (fun _ : Unit => f n))).mp (by rw [hw]; exact hLiteral)
  have hj := jumpTraceFormula_numeral R hR hmodel (Sum.inl (0 : Fin 6)) (Sum.inl 1)
    (Sum.inl 2) (Sum.inl 3) (Sum.inl 4) (Sum.inr ()) (Sum.inl 5)
    (Sum.elim w (fun _ => f n)) h hExt hl n rfl rfl
  exact (and_iff_right ((h.2.2.2.2.2 _).mpr ⟨n,rfl⟩)).trans hj

/-- Every original native set reducible to an internal trace has an internal
real witness for that same external set. -/
theorem exists_modelReal_of_setReducible (hmodel : ℕ ⊨ membershipTheory)
    (ω z A M Y : ℕ) {f : ℕ → ℕ}
    (h : StandardOmegaWitness R ω z f)
    (hExt : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
    (hLiteral : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,A,M])
    (X : Set ℕ) (hred : SetReducible X (modelTrace R f Y)) :
    ∃ Z, modelReal R ω Z ∧ modelTrace R f Z = X := by
  obtain ⟨e,he⟩ := (RelativeCode.recursiveIn_iff_exists_evalNat
    (TuringJump.oracle (modelTrace R f Y)) (TuringJump.oracle X)).mp hred
  let w : Fin 7 → ℕ := ![ω,z,A,M,Y,f e,f 1]
  let phi : membershipLanguage.Formula (Fin 7 ⊕ Unit) :=
    convergenceFuelFormula (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (Sum.inl 3)
      (Sum.inl 4) (Sum.inl 5) (Sum.inr ()) (Sum.inl 6) (Sum.inl 6)
  obtain ⟨Z,hZ⟩ := model_separation_instance R hR hmodel phi w
  refine ⟨Z,fun u hu => ((hZ u).mp hu).1,?_⟩
  ext n
  change R (f n) Z ↔ n ∈ X
  rw [hZ]
  have hw : (Sum.elim w (fun _ : Unit => f n)) ∘
      ![Sum.inl (0 : Fin 7),Sum.inl 1,Sum.inl 2,Sum.inl 3] = ![ω,z,A,M] := by
    funext i
    fin_cases i <;> rfl
  have hl := (arithmeticGraphAxioms_context R hR (0 : Fin 4) 1 2 3
    ![Sum.inl (0 : Fin 7),Sum.inl 1,Sum.inl 2,Sum.inl 3]
    (Sum.elim w (fun _ : Unit => f n))).mp (by rw [hw]; exact hLiteral)
  have hc := convergenceFuelFormula_numeral R hR hmodel
    (Sum.inl (0 : Fin 7)) (Sum.inl 1) (Sum.inl 2) (Sum.inl 3) (Sum.inl 4)
    (Sum.inl 5) (Sum.inr ()) (Sum.inl 6) (Sum.inl 6)
    (Sum.elim w (fun _ => f n)) h hExt hl e n 1 rfl rfl rfl rfl
  have hm : (1 ∈ RelativeCode.evalNat (TuringJump.oracle (modelTrace R f Y)) e n) ↔ n ∈ X := by
    rw [congrFun he n]
    change (1 ∈ Part.some (characteristic X n)) ↔ n ∈ X
    simpa only [Part.mem_some_iff,eq_comm] using characteristic_eq_one_iff X n
  exact (and_iff_right ((h.2.2.2.2.2 _).mpr ⟨n,rfl⟩)).trans (hc.trans hm)

end
end TuringJump.Models
