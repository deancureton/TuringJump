module

public import TuringJump.ModelTheory.Variables

public import TuringJump.Models.SetForcing.ConditionSmallness
public import TuringJump.Models.SetForcing.SeparationName
public import TuringJump.Models.Forcing.FormulaRenaming
public import TuringJump.Models.Cohen.MembershipSyntax
public import TuringJump.Models.Satisfaction.DefinableSubsets

/-! Actual names for definable subsets of an evaluated name. Internal ground
membership of the constructed names remains a separate obligation. -/

@[expose] public section
namespace TuringJump.Models.DefinabilityName
open CodedCohen (Formula)

/-- Relativize every original quantifier to a named set, with an explicit map
of the original free variables. -/
def relativize : {n m : ℕ} → Fin m → (Fin n → Fin m) → Formula n → Formula m
  | _, _, _, f, .mem i j => .mem (f i) (f j)
  | _, _, _, f, .eq i j => .eq (f i) (f j)
  | _, _, _, _, .falsum => .falsum
  | _, _, D, f, .and phi psi => .and (relativize D f phi) (relativize D f psi)
  | _, _, D, f, .neg phi => .neg (relativize D f phi)
  | _, m, D, f, .all phi => .all (.neg (.and (.mem (Fin.last m) D.castSucc)
      (.neg (relativize D.castSucc (CodedCohen.liftRename f) phi))))

theorem realize_relativize {n m : ℕ} (N : ZFSet) (D : Fin m)
    (f : Fin n → Fin m) (phi : Formula n) (v : Fin m → ZFSet)
    (hB : v D ⊆ N) :
    (relativize D f phi).Realize N v ↔ phi.Realize (v D) (v ∘ f) := by
  induction phi generalizing m with
  | mem i j => rfl
  | eq i j => rfl
  | falsum => rfl
  | and phi psi ihphi ihpsi => exact and_congr (ihphi D f v hB) (ihpsi D f v hB)
  | neg phi ih => exact not_congr (ih D f v hB)
  | all phi ih =>
      classical
      simp only [relativize,Formula.Realize,Fin.snoc_last,Fin.snoc_castSucc,not_and,not_not]
      constructor
      · intro h x hx
        have hh := (ih D.castSucc (CodedCohen.liftRename f) (Fin.snoc v x)
          (by simpa using hB)).mp (by
            exact h x (hB hx) hx)
        simpa only [Fin.snoc_castSucc,CodedCohen.snoc_comp_liftRename] using hh
      · intro h x _ hx
        apply (ih D.castSucc (CodedCohen.liftRename f) (Fin.snoc v x)
          (by simpa using hB)).mpr
        simpa only [Fin.snoc_castSucc,CodedCohen.snoc_comp_liftRename] using h x hx

variable {P : ZFSet} [Preorder (CodedCondition P)]

def bodyIndex (n : ℕ) : Fin (n+1) → Fin (n+2) :=
  Fin.snoc (fun i : Fin n => i.castSucc.castSucc) (Fin.last (n+1))

def candidateBody {n : ℕ} (phi : Formula (n+1)) : Formula (n+2) :=
  relativize (Fin.last n).castSucc (bodyIndex n) phi

noncomputable def candidate (S : Set ZFSet) {n : ℕ} (phi : Formula (n+1))
    (v : Fin n → ZFSet) (sigma : ZFSet) : ZFSet :=
  SetForcing.separationName (P := P) S (candidateBody phi) (Fin.snoc v sigma) sigma


theorem realize_candidateBody {n : ℕ} (N B : ZFSet) (hB : B ⊆ N)
    (phi : Formula (n+1)) (v : Fin n → ZFSet) (x : ZFSet) :
    (candidateBody phi).Realize N (Fin.snoc (Fin.snoc v B) x) ↔
      phi.Realize B (Fin.snoc v x) := by
  have he : Fin.snoc (Fin.snoc v B) x ∘ bodyIndex n = Fin.snoc v x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [bodyIndex]
  simpa only [candidateBody,Fin.snoc_castSucc,Fin.snoc_last,he] using
    realize_relativize N (Fin.last n).castSucc (bodyIndex n) phi
      (Fin.snoc (Fin.snoc v B) x) (by simpa using hB)


theorem eval_candidate {M : ZFSet} (ht : M.IsTransitive)
    (F : Order.PFilter (CodedCondition P)) (hTruth : SetForcing.LogicalTruth M F)
    {n : ℕ} (phi : Formula (n+1)) (v : Fin n → ZFSet) (hv : ∀ i, v i ∈ M)
    {sigma : ZFSet} (hs : sigma ∈ M) :
    let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
    codedNameEval G (candidate (P := P) {a | a ∈ M} phi v sigma) =
      (codedNameEval G sigma).sep fun x =>
        phi.Realize (codedNameEval G sigma) (Fin.snoc (codedNameEval G ∘ v) x) := by
  intro G
  have hv' : ∀ i : Fin (n+1), (Fin.snoc v sigma : Fin (n+1) → ZFSet) i ∈ M := by
    intro i
    exact Fin.lastCases (by simpa using hs) (fun j => by simpa using hv j) i
  have hB : codedNameEval G sigma ⊆ codedExtension M G := by
    intro x hx
    exact (codedExtension_transitive M G ht).mem_trans hx
      ((mem_codedExtension M G _).mpr ⟨sigma,hs,rfl⟩)
  apply ZFSet.ext
  intro x
  have hh := SetForcing.mem_eval_separationName ht F hTruth (candidateBody phi)
    (Fin.snoc v sigma) hv' hs x
  dsimp only at hh
  rw [candidate,hh,ZFSet.mem_sep]
  apply and_congr_right
  intro _
  have he := realize_candidateBody (codedExtension M G) (codedNameEval G sigma) hB phi
    (codedNameEval G ∘ v) x
  have hc : (fun i : Fin (n+1) => codedNameEval G ((Fin.snoc v sigma : Fin (n+1) → ZFSet) i)) =
      Fin.snoc (codedNameEval G ∘ v) (codedNameEval G sigma) :=
    Fin.comp_snoc (codedNameEval G) v sigma
  change (candidateBody phi).Realize (codedExtension M G)
    (Fin.snoc (fun i => codedNameEval G ((Fin.snoc v sigma : Fin (n+1) → ZFSet) i)) x) ↔ _
  rw [hc]
  exact he




private def literalToCoded {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit)) : Formula (n+1) :=
  Formula.ofMembership (FirstOrder.Language.BoundedFormula.relabel (n := n+1) (k := 0) Sum.inr
    (phi.relabel Fin.sumUnitToSucc))

private def codedToLiteral {n : ℕ} (phi : Formula (n+1)) :
    membershipLanguage.Formula (Fin n ⊕ Unit) :=
  phi.toMembership.toFormula.relabel (Sum.elim Empty.elim Fin.succToSumUnit)

private theorem realize_literalToCoded (B : ZFSet) {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit))
    (v : Fin n → membershipSetStructure B) (x : membershipSetStructure B) :
    (literalToCoded phi).Realize B
      (Fin.snoc (fun i => (v i).val.value) x.val.value) ↔
      phi.Realize (Sum.elim v (fun _ => x)) := by
  have he : (Fin.snoc v x : Fin (n+1) → membershipSetStructure B) ∘ Fin.sumUnitToSucc =
      Sum.elim v (fun _ => x) := by
    funext i
    cases i <;> simp [Fin.sumUnitToSucc]
  have hc := Formula.realize_ofMembership B
    (FirstOrder.Language.BoundedFormula.relabel (n := n+1) (k := 0) Sum.inr (phi.relabel Fin.sumUnitToSucc))
    (Fin.snoc v x)
  rw [FirstOrder.Language.Formula.realize_relabel_sumInr,
    FirstOrder.Language.Formula.realize_relabel,he] at hc
  have hxval := Fin.comp_snoc (fun z : membershipSetStructure B => z.val.value) v x
  change (fun i => ((Fin.snoc v x : Fin (n+1) → membershipSetStructure B) i).val.value) = _ at hxval
  rw [hxval] at hc
  exact hc

private theorem realize_codedToLiteral (B : ZFSet) {n : ℕ}
    (phi : Formula (n+1))
    (v : Fin n → membershipSetStructure B) (x : membershipSetStructure B) :
    (codedToLiteral phi).Realize (Sum.elim v (fun _ => x)) ↔
      phi.Realize B (Fin.snoc (fun i => (v i).val.value) x.val.value) := by
  rw [codedToLiteral,FirstOrder.Language.Formula.realize_relabel,
    FirstOrder.Language.BoundedFormula.realize_toFormula]
  have he : (Sum.elim v (fun _ => x) ∘ Sum.elim Empty.elim Fin.succToSumUnit) ∘ Sum.inr =
      Fin.snoc v x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.succToSumUnit]
  rw [he]
  have hh := Formula.realize_toMembership B phi (Fin.snoc v x)
  have hv : ((Sum.elim v (fun _ => x) ∘ Sum.elim Empty.elim Fin.succToSumUnit) ∘ Sum.inl :
      Empty → membershipSetStructure B) = Empty.elim := Subsingleton.elim _ _
  rw [hv]
  have hxval := Fin.comp_snoc (fun z : membershipSetStructure B => z.val.value) v x
  change (fun i => ((Fin.snoc v x : Fin (n+1) → membershipSetStructure B) i).val.value) = _ at hxval
  rw [hxval] at hh
  exact hh

/-- The finite coded syntax gives exactly the original actual Def operation. -/
theorem mem_defSubsets_iff_coded (B a : ZFSet) :
    a ∈ DefinableSubsets.defSubsets B ↔
      ∃ n : ℕ, ∃ phi : Formula (n+1), ∃ v : Fin n → B,
        (B.sep fun y => phi.Realize B (Fin.snoc (fun i => (v i).val) y)) = a := by
  classical
  constructor
  · intro ha
    obtain ⟨n,phi,v,rfl⟩ := (DefinableSubsets.mem_defSubsets_iff B a).mp ha
    refine ⟨n,literalToCoded phi,(fun i => ⟨(v i).val.value,(v i).property⟩),?_⟩
    apply ZFSet.ext
    intro y
    rw [DefinableSubsets.definableSubset,ZFSet.mem_sep,ZFSet.mem_sep]
    constructor
    · rintro ⟨hy,hphi⟩
      exact ⟨hy,hy,(realize_literalToCoded B phi v ⟨⟨y⟩,hy⟩).mp hphi⟩
    · rintro ⟨hy,_,hphi⟩
      exact ⟨hy,(realize_literalToCoded B phi v ⟨⟨y⟩,hy⟩).mpr hphi⟩
  · rintro ⟨n,phi,v,rfl⟩
    let vl : Fin n → membershipSetStructure B := fun i => ⟨⟨(v i).val⟩,(v i).property⟩
    apply (DefinableSubsets.mem_defSubsets_iff B _).mpr
    refine ⟨n,codedToLiteral phi,vl,?_⟩
    apply ZFSet.ext
    intro y
    rw [DefinableSubsets.definableSubset,ZFSet.mem_sep,ZFSet.mem_sep]
    constructor
    · rintro ⟨hy,_,hphi⟩
      exact ⟨hy,(realize_codedToLiteral B phi vl ⟨⟨y⟩,hy⟩).mp hphi⟩
    · rintro ⟨hy,hphi⟩
      exact ⟨hy,hy,(realize_codedToLiteral B phi vl ⟨⟨y⟩,hy⟩).mpr hphi⟩


end TuringJump.Models.DefinabilityName
