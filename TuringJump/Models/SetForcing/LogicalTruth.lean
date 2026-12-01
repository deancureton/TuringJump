module

public import TuringJump.Models.SetForcing.LogicalCountable
public import TuringJump.Models.Cohen.FormulaSemantics

/-! Truth on the actual evaluated extension, conditional on explicit atomic
truth and meetings of the constructed logical requirements. -/
@[expose] public section
namespace TuringJump.Models.SetForcing
open TuringJump.Models

variable {P : ZFSet} [Preorder (CodedCondition P)]

private theorem eval_snoc (G : Set ZFSet) {n : Nat} (v : Fin n → ZFSet) (τ : ZFSet) :
    (fun i => codedNameEval G (Fin.snoc (α := fun _ => ZFSet) v τ i)) =
      Fin.snoc (fun i => codedNameEval G (v i)) (codedNameEval G τ) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- All semantic quantifiers range over the actual extension. The atomic premise
concerns the same original names and the same filter, and contains no logical
truth assumption. -/
theorem logical_truth_of_meets (M : ZFSet)
    (F : Order.PFilter (CodedCondition P))
    (hA : ∀ σ ∈ M, ∀ τ ∈ M,
      ((∃ p ∈ F, ForcesMem p σ τ) ↔
        codedNameEval {q | q ∈ genericFilterSet P F} σ ∈
          codedNameEval {q | q ∈ genericFilterSet P F} τ) ∧
      ((∃ p ∈ F, ForcesEq p σ τ) ↔
        codedNameEval {q | q ∈ genericFilterSet P F} σ =
          codedNameEval {q | q ∈ genericFilterSet P F} τ))
    (hD : ∀ {n} (φ : TuringJump.Models.CodedCohen.Formula n) (v : Fin n → ZFSet), (∀ i, v i ∈ M) →
      ∃ p ∈ F, p.val ∈ logicalDecision (P := P) {x | x ∈ M} φ v)
    (hW : ∀ {n} (φ : TuringJump.Models.CodedCohen.Formula (n + 1)) (v : Fin n → ZFSet), (∀ i, v i ∈ M) →
      ∀ p ∈ F, Forces {x | x ∈ M} (.neg (.all φ)) v p →
        ∃ q ∈ F, q.val ∈ allCounterexampleDense {x | x ∈ M} φ v p) :
    ∀ {n} (φ : TuringJump.Models.CodedCohen.Formula n) (v : Fin n → ZFSet), (∀ i, v i ∈ M) →
      ((∃ p ∈ F, Forces {x | x ∈ M} φ v p) ↔
        φ.Realize (codedExtension M {q | q ∈ genericFilterSet P F})
          (fun i => codedNameEval {q | q ∈ genericFilterSet P F} (v i))) := by
  classical
  let S : Set ZFSet := {x | x ∈ M}
  let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
  have hcontra {n} (φ : TuringJump.Models.CodedCohen.Formula n) (v : Fin n → ZFSet)
      {p q : CodedCondition P} (hp : p ∈ F) (hq : q ∈ F)
      (hpos : Forces S φ v p) (hneg : Forces S (.neg φ) v q) : False := by
    obtain ⟨r, _, hrp, hrq⟩ := F.directed p hp q hq
    simp only [Forces] at hneg
    exact hneg r hrq (forces_mono S φ v hrp hpos)
  intro n φ
  induction φ with
  | mem i j =>
      intro v hv
      simpa only [Forces, TuringJump.Models.CodedCohen.Formula.Realize] using (hA (v i) (hv i) (v j) (hv j)).1
  | eq i j =>
      intro v hv
      simpa only [Forces, TuringJump.Models.CodedCohen.Formula.Realize] using (hA (v i) (hv i) (v j) (hv j)).2
  | falsum => intro v _; simp only [Forces, TuringJump.Models.CodedCohen.Formula.Realize]; aesop
  | and φ ψ ihφ ihψ =>
      intro v hv
      simp only [Forces, TuringJump.Models.CodedCohen.Formula.Realize]
      constructor
      · rintro ⟨p, hp, hφ, hψ⟩
        exact ⟨(ihφ v hv).mp ⟨p,hp,hφ⟩, (ihψ v hv).mp ⟨p,hp,hψ⟩⟩
      · rintro ⟨hφ,hψ⟩
        obtain ⟨p,hp,hφ⟩ := (ihφ v hv).mpr hφ
        obtain ⟨q,hq,hψ⟩ := (ihψ v hv).mpr hψ
        obtain ⟨r,hr,hrp,hrq⟩ := F.directed p hp q hq
        exact ⟨r,hr,forces_mono S φ v hrp hφ,forces_mono S ψ v hrq hψ⟩
  | neg φ ih =>
      intro v hv
      change (∃ p ∈ F, Forces S (.neg φ) v p) ↔ ¬ φ.Realize (codedExtension M G) _
      constructor
      · rintro ⟨p,hp,hn⟩ ht
        obtain ⟨q,hq,hφ⟩ := (ih v hv).mpr ht
        exact hcontra φ v hq hp hφ hn
      · intro hn
        obtain ⟨p,hp,hd⟩ := hD φ v hv
        rcases (mem_logicalDecision S φ v p).mp hd with hφ | hφ
        · exact (hn ((ih v hv).mp ⟨p,hp,hφ⟩)).elim
        · exact ⟨p,hp,hφ⟩
  | all φ ih =>
      intro v hv
      have hvs (τ : ZFSet) (hτ : τ ∈ M) : ∀ i, Fin.snoc (α := fun _ => ZFSet) v τ i ∈ M := by
        intro i
        exact Fin.lastCases (by simpa) (fun j => by simpa using hv j) i
      change (∃ p ∈ F, Forces S (.all φ) v p) ↔
        ∀ x ∈ codedExtension M G, φ.Realize (codedExtension M G) (Fin.snoc _ x)
      constructor
      · rintro ⟨p,hp,hφ⟩ x hx
        obtain ⟨τ,hτ,rfl⟩ := (mem_codedExtension M G x).mp hx
        rw [← eval_snoc]
        apply (ih (Fin.snoc (α := fun _ => ZFSet) v τ) (hvs τ hτ)).mp
        exact ⟨p,hp,by simpa only [Forces] using hφ τ hτ⟩
      · intro ht
        obtain ⟨p,hp,hd⟩ := hD (.all φ) v hv
        rcases (mem_logicalDecision S (.all φ) v p).mp hd with hφ | hn
        · exact ⟨p,hp,hφ⟩
        · obtain ⟨q,hq,hw⟩ := hW φ v hv p hp hn
          rcases (mem_allCounterexampleDense S φ v p q).mp hw with hc | hw
          · obtain ⟨r,_,hrq,hrp⟩ := F.directed q hq p hp
            exact (hc ⟨r,hrq,hrp⟩).elim
          · obtain ⟨τ,hτ,hnτ⟩ := hw
            have hx := ht (codedNameEval G τ) ((mem_codedExtension M G _).mpr ⟨τ,hτ,rfl⟩)
            rw [← eval_snoc] at hx
            obtain ⟨r,hr,hrφ⟩ := (ih (Fin.snoc (α := fun _ => ZFSet) v τ) (hvs τ hτ)).mpr hx
            exact (hcontra φ (Fin.snoc (α := fun _ => ZFSet) v τ) hr hq hrφ hnτ).elim

/-- Meeting the explicitly constructed family supplies exactly the two logical
meeting hypotheses; atomic truth remains an explicit, independent premise. -/
theorem logical_truth_of_requirement_meets (M : ZFSet)
    (F : Order.PFilter (CodedCondition P))
    (hA : ∀ σ ∈ M, ∀ τ ∈ M,
      ((∃ p ∈ F, ForcesMem p σ τ) ↔
        codedNameEval {q | q ∈ genericFilterSet P F} σ ∈
          codedNameEval {q | q ∈ genericFilterSet P F} τ) ∧
      ((∃ p ∈ F, ForcesEq p σ τ) ↔
        codedNameEval {q | q ∈ genericFilterSet P F} σ =
          codedNameEval {q | q ∈ genericFilterSet P F} τ))
    (hmeet : ∀ D ∈ logicalRequirementSet (P := P) M, ∃ p ∈ F, p.val ∈ D) :
    ∀ {n} (φ : TuringJump.Models.CodedCohen.Formula n) (v : Fin n → ZFSet), (∀ i, v i ∈ M) →
      ((∃ p ∈ F, Forces {x | x ∈ M} φ v p) ↔
        φ.Realize (codedExtension M {q | q ∈ genericFilterSet P F})
          (fun i => codedNameEval {q | q ∈ genericFilterSet P F} (v i))) := by
  apply logical_truth_of_meets M F hA
  · intro n φ v hv
    exact hmeet _ ⟨.inl ⟨n,φ,fun i => ⟨v i,hv i⟩⟩,rfl⟩
  · intro n φ v hv p _ hp
    exact hmeet _ ⟨.inr ⟨⟨n,φ,(fun i => ⟨v i,hv i⟩),p⟩,hp⟩,rfl⟩

end TuringJump.Models.SetForcing
