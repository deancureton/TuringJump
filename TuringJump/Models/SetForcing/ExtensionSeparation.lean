module

public import TuringJump.Models.SetForcing.SeparationName
public import TuringJump.Models.Cohen.MembershipSyntax

/-! Literal separation in the actual valuation extension. The only additional
closure obligation is membership of the displayed concrete separation names in
the ground set; no separation axiom for the extension is assumed. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open CodedCohen (Formula)

variable {P : ZFSet} [Preorder (CodedCondition P)]
open FirstOrder FirstOrder.Language

/-- Bind all original free variables, with the candidate in the last slot. -/
private def bindSeparation {n : ℕ}
    (φ : membershipLanguage.Formula (Fin n ⊕ Unit)) :
    membershipLanguage.BoundedFormula Empty (n+1) :=
  BoundedFormula.relabel
    (Sum.elim (fun i => Sum.inr i.castSucc) (fun _ => Sum.inr (Fin.last n))) φ

private theorem realize_bindSeparation {n : ℕ} (N : ZFSet)
    (φ : membershipLanguage.Formula (Fin n ⊕ Unit))
    (v : Fin n → membershipSetStructure N) (x : membershipSetStructure N) :
    (bindSeparation φ).Realize Empty.elim (Fin.snoc v x) ↔
      φ.Realize (Sum.elim v (fun _ => x)) := by
  rw [bindSeparation, BoundedFormula.realize_relabel]
  have he : Sum.elim (Empty.elim : Empty → membershipSetStructure N)
      (Fin.snoc v x ∘ Fin.castAdd 0) ∘
      Sum.elim (fun i : Fin n => Sum.inr i.castSucc)
        (fun _ : Unit => Sum.inr (Fin.last n)) = Sum.elim v (fun _ => x) := by
    funext i
    cases i with
    | inl i => simp
    | inr u => cases u; simp
  rw [he]
  unfold FirstOrder.Language.Formula.Realize
  rw [Subsingleton.elim (Fin.snoc v x ∘ Fin.natAdd (n+1))
    (default : Fin 0 → membershipSetStructure N)]

/-- Concrete separation-name closure gives every literal original separation
schema, for unrestricted formulas and all finite parameter valuations. -/
theorem codedExtension_realize_separation_schema {M : ZFSet} (ht : M.IsTransitive)
    (F : Order.PFilter (CodedCondition P)) (hTruth : LogicalTruth M F)
    (hsep : ∀ {n} (phi : Formula (n+1)) (v : Fin n → ZFSet),
      (∀ i, v i ∈ M) → ∀ sigma ∈ M,
        separationName (P := P) {x | x ∈ M} phi v sigma ∈ M)
    (n : ℕ) (φ : membershipLanguage.Formula (Fin (n+1) ⊕ Unit)) :
    membershipSetStructure (codedExtension M {q | q ∈ genericFilterSet P F}) ⊨
      membershipSchemaSentence (.separation n φ) := by
  classical
  let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
  let N := codedExtension M G
  simp only [membershipSchemaSentence, Sentence.Realize,
    FirstOrder.Language.Formula.realize_iAlls, FirstOrder.Language.Formula.realize_relabel]
  intro v
  change (separationFormula φ 0).Realize v
  simp only [separationFormula, FirstOrder.Language.Formula.realize_iExs,
    FirstOrder.Language.Formula.realize_iAlls, FirstOrder.Language.Formula.realize_iff,
    FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_relabel]
  have hv (i : Fin (n+1)) := (mem_codedExtension M G (v i).val.value).mp (v i).property
  choose names hnames heval using hv
  let psi := Formula.ofMembership (bindSeparation φ)
  let tau := separationName (P := P) {x | x ∈ M} psi names (names 0)
  have htau : tau ∈ M := hsep psi names hnames (names 0) (hnames 0)
  let b : membershipSetStructure N :=
    ⟨⟨codedNameEval G tau⟩, (mem_codedExtension M G _).mpr ⟨tau,htau,rfl⟩⟩
  refine ⟨fun _ => b, ?_⟩
  intro z
  change (z ()).val.value ∈ codedNameEval G tau ↔
    (z ()).val.value ∈ (v 0).val.value ∧ φ.Realize _
  have hmem := mem_eval_separationName ht F hTruth psi names hnames
    (hnames 0) (z ()).val.value
  dsimp only at hmem
  rw [hmem]
  change (z ()).val.value ∈ codedNameEval G (names 0) ∧
    psi.Realize N (Fin.snoc (fun i => codedNameEval G (names i)) (z ()).val.value) ↔ _
  rw [heval 0]
  have hval : (fun i => codedNameEval G (names i)) = fun i => (v i).val.value :=
    funext heval
  rw [hval]
  have hcomp : (fun i => (Fin.snoc (α := fun _ => membershipSetStructure N) v (z ()) i).val.value) =
      Fin.snoc (fun i => (v i).val.value) (z ()).val.value :=
    Fin.comp_snoc (fun y : membershipSetStructure N => y.val.value) v (z ())
  rw [← hcomp, Formula.realize_ofMembership N (bindSeparation φ),
    realize_bindSeparation N φ v (z ())]
  have henv :
      (Sum.elim (Sum.elim v (fun _ : Unit => b)) z) ∘
        Sum.elim (fun i => Sum.inl (Sum.inl i)) (fun _ : Unit => Sum.inr ()) =
      Sum.elim v (fun _ : Unit => z ()) := by
    funext i
    cases i with
    | inl i => rfl
    | inr u => cases u; rfl
  rw [henv]

end TuringJump.Models.SetForcing
