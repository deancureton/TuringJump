module

public import TuringJump.Coding.Membership.SyntaxRealization
public import TuringJump.Models.Membership.Theory

/-! # Uniform encoded truth and all actual membership schemas -/

@[expose] public section
open FirstOrder FirstOrder.Language
namespace TuringJump.Coding.MembershipSyntax
open TuringJump.Models

/-- Separation for every valid actual syntax code and every finite parameter list. -/
def UniformSeparation (R : ℕ → ℕ → Prop) : Prop :=
  ∀ n l x, Valid n → ∃ y, ∀ u, R u y ↔ R u x ∧ Sat R n (consCode u l)

/-- Replacement for every valid actual syntax code and every finite parameter list. -/
def UniformReplacement (R : ℕ → ℕ → Prop) : Prop :=
  ∀ n l x, Valid n →
    (∀ u, R u x → ∃! v, Sat R n (consCode u (consCode v l))) →
    ∃ y, ∀ v, R v y ↔ ∃ u, R u x ∧ Sat R n (consCode u (consCode v l))

section

-- These results quantify over arbitrary membership interpretations on ℕ.
set_option linter.concreteInstances false

variable [membershipLanguage.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ,
      Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))

include hR



/-- Exact separation-instance semantics for an arbitrary membership relation. -/
theorem separationFormula_iff {α : Type} (phi : membershipLanguage.Formula (α ⊕ Unit))
    (a : α) (w : α → ℕ) :
    (separationFormula phi a).Realize w ↔
      ∃ y, ∀ u, R u y ↔ R u (w a) ∧ phi.Realize (Sum.elim w (fun _ => u)) := by
  simp only [separationFormula, Formula.realize_iExs, Formula.realize_iAlls,
    Formula.realize_iff, Formula.realize_inf, Models.memFormula_semantics hR, Formula.realize_relabel]
  have hv (y u : Unit → ℕ) :
      ((fun a => Sum.elim (Sum.elim w y) u a) ∘
        Sum.elim (fun x => Sum.inl (Sum.inl x)) (fun _ : Unit => Sum.inr ())) =
        Sum.elim w u := by
    funext i
    cases i <;> rfl
  simp only [hv, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y (), fun u => ?_⟩
    exact hy (fun _ => u)
  · rintro ⟨y, hy⟩
    exact ⟨fun _ => y, fun u => hy (u ())⟩

omit hR [membershipLanguage.Structure ℕ] in
private theorem unique_unit_nat (P : ℕ → Prop) :
    (∃! f : Unit → ℕ, P (f ())) ↔ ∃! x, P x := by
  constructor
  · rintro ⟨f, hf, hu⟩
    exact ⟨f (), hf, fun x hx => congrFun (hu (fun _ => x) hx) ()⟩
  · rintro ⟨x, hx, hu⟩
    refine ⟨fun _ => x, hx, fun f hf => ?_⟩
    funext u
    cases u
    exact hu (f ()) hf

omit hR in
private theorem realize_binary_nat {α β : Type}
    (phi : membershipLanguage.Formula (α ⊕ Fin 2)) (p : α → β) (x y : β)
    (w : β → ℕ) :
    (binaryInstance phi p x y).Realize w ↔
      phi.Realize (Sum.elim (w ∘ p) ![w x, w y]) := by
  rw [binaryInstance, Formula.realize_relabel]
  have he : w ∘ Sum.elim p ![x,y] = Sum.elim (w ∘ p) ![w x,w y] := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => fin_cases i <;> rfl
  rw [he]

/-- Exact replacement-instance semantics, with actual unique output. -/
theorem replacementFormula_iff {α : Type} (phi : membershipLanguage.Formula (α ⊕ Fin 2))
    (a : α) (w : α → ℕ) :
    (replacementFormula phi a).Realize w ↔
      (∀ u, R u (w a) → ∃! v, phi.Realize (Sum.elim w ![u, v])) →
      ∃ y, ∀ v, R v y ↔ ∃ u, R u (w a) ∧ phi.Realize (Sum.elim w ![u, v]) := by
  simp only [replacementFormula, Formula.realize_imp, Formula.realize_iAlls,
    Formula.realize_iExsUnique, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iff, Models.memFormula_semantics hR, realize_binary_nat, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h hr
    obtain ⟨y, hy⟩ := h (fun u hu => (unique_unit_nat _).mpr (hr (u ()) hu))
    refine ⟨y (), fun v => ?_⟩
    constructor
    · intro hv
      obtain ⟨u, hu, hp⟩ := (hy (fun _ => v)).mp hv
      exact ⟨u (), hu, hp⟩
    · rintro ⟨u, hu, hp⟩
      exact (hy (fun _ => v)).mpr ⟨fun _ => u, hu, hp⟩
  · intro h hr
    obtain ⟨y, hy⟩ := h (fun u hu => (unique_unit_nat _).mp (hr (fun _ => u) hu))
    refine ⟨fun _ => y, fun v => ?_⟩
    constructor
    · intro hv
      obtain ⟨u, hu, hp⟩ := (hy (v ())).mp hv
      exact ⟨fun _ => u, hu, hp⟩
    · rintro ⟨u, hu, hp⟩
      exact (hy (v ())).mpr ⟨u (), hu, hp⟩

/-- Literal finite-parameter schema syntax, with its distinguished slots first. -/
def schemaSyntax {n slots : ℕ}
    (phi : membershipLanguage.Formula (Fin (n + 1) ⊕ Fin slots)) : MembershipSyntax :=
  ofBounded (Sum.elim (Sum.elim (fun i => i.val + slots) (fun i => i.val)) Fin.elim0) phi

theorem evaluate_schemaSyntax {n slots : ℕ}
    (phi : membershipLanguage.Formula (Fin (n + 1) ⊕ Fin slots)) (theta : ℕ → ℕ) :
    evaluate R (schemaSyntax phi) theta ↔
      phi.Realize (Sum.elim (fun i => theta (i.val + slots)) (fun i => theta i.val)) := by
  rw [schemaSyntax, evaluate_ofBounded R hR]
  unfold Formula.Realize
  apply iff_of_eq
  congr 1
  · funext i
    cases i <;> rfl
  · exact Subsingleton.elim _ _

private theorem sat_unary {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n + 1) ⊕ Unit))
    (w : Fin (n + 1) → ℕ) (u : ℕ) :
    Sat R (encode (schemaSyntax (phi.relabel (Sum.map id (fun _ => (0 : Fin 1))))))
      (consCode u (valuationCode (n + 1) (fun i => if h : i < n + 1 then w ⟨i,h⟩ else 0))) ↔
    phi.Realize (Sum.elim w (fun _ => u)) := by
  rw [sat_encode, evaluate_schemaSyntax R hR, Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext i
  cases i with
  | inl i =>
    have hi : ¬ n < i.val := by omega
    simp [readCode_consCode, shiftFin, readCode_valuationCode, i.isLt, hi]
  | inr i => cases i; simp [readCode_consCode, shiftFin]

/-- Uniform separation entails every actual finite-parameter separation instance. -/
theorem UniformSeparation.realize_instance (hs : UniformSeparation R) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n + 1) ⊕ Unit)) (w : Fin (n + 1) → ℕ) :
    (separationFormula phi 0).Realize w := by
  rw [separationFormula_iff R hR]
  obtain ⟨y, hy⟩ := hs _
    (valuationCode (n + 1) (fun i => if h : i < n + 1 then w ⟨i,h⟩ else 0)) (w 0)
    (valid_encode (schemaSyntax (phi.relabel (Sum.map id (fun _ => (0 : Fin 1))))))
  exact ⟨y, fun u => (hy u).trans (and_congr_right (fun _ => sat_unary R hR phi w u))⟩

private theorem sat_binary {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n + 1) ⊕ Fin 2))
    (w : Fin (n + 1) → ℕ) (u v : ℕ) :
    Sat R (encode (schemaSyntax phi))
      (consCode u (consCode v
        (valuationCode (n + 1) (fun i => if h : i < n + 1 then w ⟨i,h⟩ else 0)))) ↔
    phi.Realize (Sum.elim w ![u,v]) := by
  rw [sat_encode, evaluate_schemaSyntax R hR]
  apply iff_of_eq
  congr 1
  funext i
  cases i with
  | inl i =>
    have hi : ¬ n < i.val := by omega
    simp [readCode_consCode, shiftFin, readCode_valuationCode, i.isLt, hi]
  | inr i => fin_cases i <;> simp [readCode_consCode, shiftFin]

/-- Uniform replacement entails every actual finite-parameter replacement instance. -/
theorem UniformReplacement.realize_instance (hs : UniformReplacement R) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin (n + 1) ⊕ Fin 2)) (w : Fin (n + 1) → ℕ) :
    (replacementFormula phi 0).Realize w := by
  rw [replacementFormula_iff R hR]
  intro hh
  have hcode (u v : ℕ) := sat_binary R hR phi w u v
  obtain ⟨y, hy⟩ := hs _
    (valuationCode (n + 1) (fun i => if h : i < n + 1 then w ⟨i,h⟩ else 0)) (w 0)
    (valid_encode (schemaSyntax phi)) (fun u hu => by
      simpa only [hcode] using hh u hu)
  refine ⟨y, fun v => (hy v).trans ?_⟩
  exact exists_congr (fun u => and_congr_right (fun _ => hcode u v))

/-- Uniform encoded schemes imply the entire actual first-order schema theory. -/
theorem model_schemaTheory_of_uniform (hs : UniformSeparation R) (hr : UniformReplacement R) :
    ℕ ⊨ membershipSchemaTheory := by
  rw [Theory.model_iff]
  rintro _ ⟨i, rfl⟩
  cases i with
  | separation n phi =>
    simp only [membershipSchemaSentence, Sentence.Realize, Formula.realize_iAlls,
      Formula.realize_relabel]
    intro w
    exact hs.realize_instance R hR phi w
  | replacement n phi =>
    simp only [membershipSchemaSentence, Sentence.Realize, Formula.realize_iAlls,
      Formula.realize_relabel]
    intro w
    exact hr.realize_instance R hR phi w

/-- Reserve parameter zero for the set to which the schema is applied. -/
private noncomputable def schemaParameterFormula (phi : MembershipSyntax) (slots : ℕ) :
    membershipLanguage.Formula (Fin (supportBound phi + 2) ⊕ Fin slots) :=
  (parameterFormula phi slots).relabel (Sum.map Fin.succ id)

private noncomputable def unarySchemaFormula (phi : MembershipSyntax) :
    membershipLanguage.Formula (Fin (supportBound phi + 2) ⊕ Unit) :=
  (schemaParameterFormula phi 1).relabel (Sum.map id (fun _ => ()))

private theorem unarySchemaFormula_iff (phi : MembershipSyntax) (l x u : ℕ) :
    (unarySchemaFormula phi).Realize
      (Sum.elim (Fin.cases x (fun i => readCode l i.val)) (fun _ => u)) ↔
      Sat R (encode phi) (consCode u l) := by
  rw [unarySchemaFormula, Formula.realize_relabel, schemaParameterFormula,
    Formula.realize_relabel, sat_encode, readCode_consCode]
  have he :
      ((Sum.elim (Fin.cases x (fun i : Fin (supportBound phi + 1) => readCode l i.val))
        (fun _ : Unit => u)) ∘ Sum.map id (fun _ : Fin 1 => ()) ∘ Sum.map Fin.succ id) =
      Sum.elim (fun i : Fin (supportBound phi + 1) => shiftFin u (readCode l) (i.val + 1))
        (fun i : Fin 1 => shiftFin u (readCode l) i.val) := by
    funext i
    cases i with
    | inl i => simp [Function.comp_def, shiftFin]
    | inr i => fin_cases i; rfl
  rw [Function.comp_assoc, he]
  exact realize_parameterFormula R hR phi 1 _

private theorem binarySchemaFormula_iff (phi : MembershipSyntax) (l x u v : ℕ) :
    (schemaParameterFormula phi 2).Realize
      (Sum.elim (Fin.cases x (fun i => readCode l i.val)) ![u,v]) ↔
      Sat R (encode phi) (consCode u (consCode v l)) := by
  rw [schemaParameterFormula, Formula.realize_relabel, sat_encode, readCode_consCode,
    readCode_consCode]
  have he :
      ((Sum.elim (Fin.cases x (fun i : Fin (supportBound phi + 1) => readCode l i.val))
        ![u,v]) ∘ Sum.map Fin.succ id) =
      Sum.elim (fun i : Fin (supportBound phi + 1) =>
        shiftFin u (shiftFin v (readCode l)) (i.val + 2))
        (fun i : Fin 2 => shiftFin u (shiftFin v (readCode l)) i.val) := by
    funext i
    cases i with
    | inl i => simp [shiftFin]
    | inr i => fin_cases i <;> rfl
  rw [he]
  exact realize_parameterFormula R hR phi 2 _

/-- Actual schema models satisfy every encoded separation instance. -/
theorem uniformSeparation_of_model_schemaTheory (hm : ℕ ⊨ membershipSchemaTheory) :
    UniformSeparation R := by
  intro n l x hn
  obtain ⟨phi, rfl⟩ := hn
  have hi : ℕ ⊨ membershipSchemaSentence
      (.separation (supportBound phi + 1) (unarySchemaFormula phi)) :=
    by
      rw [Theory.model_iff] at hm
      exact hm _ ⟨_, rfl⟩
  simp only [membershipSchemaSentence, Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_relabel] at hi
  have hs := (separationFormula_iff R hR _ _ _).mp
    (hi (Fin.cases x (fun i => readCode l i.val)))
  simp only [Function.comp_def, Sum.elim_inr] at hs
  obtain ⟨y, hy⟩ := hs
  refine ⟨y, fun u => ?_⟩
  exact (hy u).trans (and_congr_right (fun _ => unarySchemaFormula_iff R hR phi l x u))

/-- Actual schema models satisfy every encoded replacement instance. -/
theorem uniformReplacement_of_model_schemaTheory (hm : ℕ ⊨ membershipSchemaTheory) :
    UniformReplacement R := by
  intro n l x hn hh
  obtain ⟨phi, rfl⟩ := hn
  have hi : ℕ ⊨ membershipSchemaSentence
      (.replacement (supportBound phi + 1) (schemaParameterFormula phi 2)) :=
    by
      rw [Theory.model_iff] at hm
      exact hm _ ⟨_, rfl⟩
  simp only [membershipSchemaSentence, Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_relabel] at hi
  have hs := (replacementFormula_iff R hR _ _ _).mp
    (hi (Fin.cases x (fun i => readCode l i.val)))
  simp only [Function.comp_def, Sum.elim_inr] at hs
  have he (u v : ℕ) := binarySchemaFormula_iff R hR phi l x u v
  obtain ⟨y, hy⟩ := hs (fun u hu => by simpa only [he] using hh u hu)
  refine ⟨y, fun v => (hy v).trans ?_⟩
  exact exists_congr (fun u => and_congr_right (fun _ => he u v))

/-- Encoded truth characterizes all actual finite-parameter membership schemas. -/
theorem model_schemaTheory_iff_uniform :
    (ℕ ⊨ membershipSchemaTheory) ↔ UniformSeparation R ∧ UniformReplacement R :=
  ⟨fun hm => ⟨uniformSeparation_of_model_schemaTheory R hR hm,
    uniformReplacement_of_model_schemaTheory R hR hm⟩,
    fun h => model_schemaTheory_of_uniform R hR h.1 h.2⟩

end

/-- The actual natural-number membership structure for any relation R. -/
@[instance_reducible] def natMembershipStructure (R : ℕ → ℕ → Prop) : membershipLanguage.Structure ℕ where
  funMap := fun f => nomatch f
  RelMap := fun r a => match r with
    | .le => R (a 0) (a 1)


end TuringJump.Coding.MembershipSyntax
