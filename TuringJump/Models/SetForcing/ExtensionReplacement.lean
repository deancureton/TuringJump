module

public import TuringJump.Models.SetForcing.ReplacementName
public import TuringJump.Models.Cohen.MembershipSyntax

/-! Literal Replacement from concrete bounded range names. The two lower
realization obligations, range-name closure and candidate coverage, are explicit.
Neither is an assumption that the extension already has Replacement. -/
@[expose] public section
namespace TuringJump.Models.SetForcing
open CodedCohen (Formula)
variable {P : ZFSet} [Preorder (CodedCondition P)]
open FirstOrder FirstOrder.Language

private theorem realize_memFormula_carrier {α : Type} (N : ZFSet)
    (x y : α) (w : α → membershipSetStructure N) :
    (memFormula x y).Realize w ↔ (w x).val.value ∈ (w y).val.value := Iff.rfl

private theorem realize_binaryInstance_carrier {α β : Type} (N : ZFSet)
    (φ : membershipLanguage.Formula (α ⊕ Fin 2)) (p : α → β) (x y : β)
    (w : β → membershipSetStructure N) :
    (binaryInstance φ p x y).Realize w ↔
      φ.Realize (Sum.elim (w ∘ p) ![w x,w y]) := by
  rw [binaryInstance, FirstOrder.Language.Formula.realize_relabel]
  have he : w ∘ Sum.elim p ![x,y] = Sum.elim (w ∘ p) ![w x,w y] := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => fin_cases i <;> rfl
  rw [he]

/-- Bind parameters, input, and output into distinct finite slots. -/
private def bindReplacement {n : ℕ}
    (φ : membershipLanguage.Formula (Fin n ⊕ Fin 2)) :
    membershipLanguage.BoundedFormula Empty (n+2) :=
  BoundedFormula.relabel (Sum.elim
    (fun i : Fin n => Sum.inr i.castSucc.castSucc)
    (fun i : Fin 2 => Sum.inr ((![(Fin.last n).castSucc, Fin.last (n+1)] : Fin 2 → Fin (n+2)) i))) φ

private theorem realize_bindReplacement {n : ℕ} (N : ZFSet)
    (φ : membershipLanguage.Formula (Fin n ⊕ Fin 2))
    (v : Fin n → membershipSetStructure N) (x y : membershipSetStructure N) :
    (bindReplacement φ).Realize Empty.elim (Fin.snoc (Fin.snoc v x) y) ↔
      φ.Realize (Sum.elim v ![x,y]) := by
  rw [bindReplacement, BoundedFormula.realize_relabel]
  have he : Sum.elim (Empty.elim : Empty → membershipSetStructure N)
      (Fin.snoc (Fin.snoc v x) y ∘ Fin.castAdd 0) ∘
      Sum.elim (fun i : Fin n => Sum.inr i.castSucc.castSucc)
        (fun i : Fin 2 => Sum.inr ((![(Fin.last n).castSucc, Fin.last (n+1)] : Fin 2 → Fin (n+2)) i)) = Sum.elim v ![x,y] := by
    funext i
    cases i with
    | inl i => simp
    | inr i => fin_cases i <;> simp
  rw [he]
  unfold FirstOrder.Language.Formula.Realize
  rw [Subsingleton.elim (Fin.snoc (Fin.snoc v x) y ∘ Fin.natAdd (n+2))
    (default : Fin 0 → membershipSetStructure N)]

/-- The explicit lower candidate interface uses only total single-valued
semantics, and asks for names of witnesses, not an image set in the extension. -/
def ReplacementCandidateCoverage (M : ZFSet)
    (F : Order.PFilter (CodedCondition P)) : Prop :=
  let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
  let N := codedExtension M G
  ∀ {n} (phi : Formula (n+2)) (v : Fin n → ZFSet),
    (∀ i, v i ∈ M) → ∀ sigma ∈ M,
    (∀ x ∈ codedNameEval G sigma, ∃! y, y ∈ N ∧
      phi.Realize N (Fin.snoc (Fin.snoc (fun i => codedNameEval G (v i)) x) y)) →
    ∃ C ∈ M, ∀ x ∈ codedNameEval G sigma, ∃ nu ∈ C,
      phi.Realize N (Fin.snoc (Fin.snoc (fun i => codedNameEval G (v i)) x)
        (codedNameEval G nu))

/-- Concrete range names realize the semantic functional image. The hypotheses
remain lower realization obligations on the original names. -/
theorem replacement_image_mem_codedExtension {M : ZFSet} (ht : M.IsTransitive)
    (F : Order.PFilter (CodedCondition P)) (hTruth : LogicalTruth M F)
    (hrange : ∀ {n} (phi : Formula (n+2)) (v : Fin n → ZFSet),
      (∀ i, v i ∈ M) → ∀ sigma ∈ M, ∀ C ∈ M,
        replacementRangeName (P := P) {a | a ∈ M} phi v sigma C ∈ M)
    (hcover : ReplacementCandidateCoverage M F)
    {n} (phi : Formula (n+2)) (v : Fin n → ZFSet) (hv : ∀ i, v i ∈ M)
    (sigma : ZFSet) (hs : sigma ∈ M) :
    let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
    let N := codedExtension M G
    let w := fun i => codedNameEval G (v i)
    (∀ x ∈ codedNameEval G sigma, ∃! y, y ∈ N ∧
      phi.Realize N (Fin.snoc (Fin.snoc w x) y)) →
    ZFSet.sep (fun y => ∃ x ∈ codedNameEval G sigma,
      phi.Realize N (Fin.snoc (Fin.snoc w x) y)) N ∈ N := by
  intro G N w htotal
  obtain ⟨C,hC,hbound⟩ := hcover phi v hv sigma hs htotal
  have he := eval_replacementRangeName_eq_sep ht F hTruth phi v hv hs hC
  dsimp only at he
  have hu : ∀ x ∈ codedNameEval G sigma, ∀ y ∈ N, ∀ z ∈ N,
      phi.Realize N (Fin.snoc (Fin.snoc w x) y) →
      phi.Realize N (Fin.snoc (Fin.snoc w x) z) → y = z := by
    intro x hx y hy z hz hpy hpz
    obtain ⟨a,_,ha⟩ := htotal x hx
    exact (ha y ⟨hy,hpy⟩).trans (ha z ⟨hz,hpz⟩).symm
  rw [← he hu hbound]
  exact (mem_codedExtension M G _).mpr
    ⟨_,hrange phi v hv sigma hs C hC,rfl⟩

/-- All original literal Replacement instances, conditional on the two displayed
lower name-realization obligations for this actual ground and filter. -/
theorem codedExtension_realize_replacement_schema {M : ZFSet} (ht : M.IsTransitive)
    (F : Order.PFilter (CodedCondition P)) (hTruth : LogicalTruth M F)
    (hrange : ∀ {n} (phi : Formula (n+2)) (v : Fin n → ZFSet),
      (∀ i, v i ∈ M) → ∀ sigma ∈ M, ∀ C ∈ M,
        replacementRangeName (P := P) {a | a ∈ M} phi v sigma C ∈ M)
    (hcover : ReplacementCandidateCoverage M F)
    (n : ℕ) (φ : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2)) :
    membershipSetStructure (codedExtension M {q | q ∈ genericFilterSet P F}) ⊨
      membershipSchemaSentence (.replacement n φ) := by
  classical
  let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
  let N := codedExtension M G
  simp only [membershipSchemaSentence, Sentence.Realize,
    FirstOrder.Language.Formula.realize_iAlls, FirstOrder.Language.Formula.realize_relabel]
  intro v
  change (replacementFormula φ 0).Realize v
  simp only [replacementFormula, FirstOrder.Language.Formula.realize_imp,
    FirstOrder.Language.Formula.realize_iAlls, FirstOrder.Language.Formula.realize_iExsUnique,
    FirstOrder.Language.Formula.realize_iExs, FirstOrder.Language.Formula.realize_inf,
    FirstOrder.Language.Formula.realize_iff, realize_memFormula_carrier, realize_binaryInstance_carrier]
  let R (x y : membershipSetStructure N) := φ.Realize (Sum.elim v ![x,y])
  change (∀ x : Unit → membershipSetStructure N, (x ()).val.value ∈ (v 0).val.value →
    ∃! y : Unit → membershipSetStructure N, R (x ()) (y ())) →
    ∃ b : Unit → membershipSetStructure N, ∀ y : Unit → membershipSetStructure N,
      (y ()).val.value ∈ (b ()).val.value ↔
        ∃ x : Unit → membershipSetStructure N,
          (x ()).val.value ∈ (v 0).val.value ∧ R (x ()) (y ())
  intro h
  have hv (i : Fin (n+1)) := (mem_codedExtension M G (v i).val.value).mp (v i).property
  choose names hnames heval using hv
  let psi := Formula.ofMembership (bindReplacement φ)
  have htranslate (x y : membershipSetStructure N) :
      psi.Realize N (Fin.snoc (Fin.snoc (fun i => codedNameEval G (names i))
        x.val.value) y.val.value) ↔ R x y := by
    have hv' : (fun i => codedNameEval G (names i)) = fun i => (v i).val.value :=
      funext heval
    rw [hv']
    have hcomp : (fun i => (Fin.snoc (α := fun _ => membershipSetStructure N) (Fin.snoc v x) y i).val.value) =
        Fin.snoc (Fin.snoc (fun i => (v i).val.value) x.val.value) y.val.value := by
      simp only [← Function.comp_def, Fin.comp_snoc]
      rfl
    rw [← hcomp, Formula.realize_ofMembership N (bindReplacement φ),
      realize_bindReplacement N φ v x y]
  have htotal : ∀ x ∈ codedNameEval G (names 0), ∃! y, y ∈ N ∧
      psi.Realize N (Fin.snoc (Fin.snoc (fun i => codedNameEval G (names i)) x) y) := by
    intro x hx
    rw [heval 0] at hx
    have hxN : x ∈ N := (codedExtension_transitive M G ht).mem_trans hx (v 0).property
    let X : membershipSetStructure N := ⟨⟨x⟩,hxN⟩
    obtain ⟨f,hf,hu⟩ := h (fun _ => X) hx
    refine ⟨(f ()).val.value, ⟨(f ()).property,(htranslate X (f ())).mpr hf⟩,?_⟩
    rintro y ⟨hy,hpy⟩
    let Y : membershipSetStructure N := ⟨⟨y⟩,hy⟩
    have he := congrFun (hu (fun _ => Y) ((htranslate X Y).mp hpy)) ()
    exact congrArg (fun a : membershipSetStructure N => a.val.value) he
  let bval := ZFSet.sep (fun y => ∃ x ∈ codedNameEval G (names 0),
    psi.Realize N (Fin.snoc (Fin.snoc (fun i => codedNameEval G (names i)) x) y)) N
  have hb : bval ∈ N := replacement_image_mem_codedExtension ht F hTruth hrange hcover
    psi names hnames (names 0) (hnames 0) htotal
  let b : membershipSetStructure N := ⟨⟨bval⟩,hb⟩
  refine ⟨fun _ => b,?_⟩
  intro y
  change (y ()).val.value ∈ bval ↔ _
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_,x,hx,hxy⟩
    have hxN : x ∈ N := (codedExtension_transitive M G ht).mem_trans hx
      ((mem_codedExtension M G _).mpr ⟨names 0,hnames 0,rfl⟩)
    let X : membershipSetStructure N := ⟨⟨x⟩,hxN⟩
    exact ⟨fun _ => X, by simpa only [heval 0] using hx,
      (htranslate X (y ())).mp hxy⟩
  · rintro ⟨x,hx,hxy⟩
    exact ⟨(y ()).property,(x ()).val.value, by simpa only [heval 0] using hx,
      (htranslate (x ()) (y ())).mpr hxy⟩

end TuringJump.Models.SetForcing
