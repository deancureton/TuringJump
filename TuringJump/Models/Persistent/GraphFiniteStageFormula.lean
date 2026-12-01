module

public import TuringJump.ModelTheory.Variables

public import TuringJump.Models.DefinableUniverse.FiniteStageFormula
public import TuringJump.Models.Persistent.RelativeGraphDefinition

/-! Actual fixed finite-formula existence for the same persistent canonical
graph, from original countable ZF hypotheses. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.PersistentGraphFiniteStage
open FirstOrder FirstOrder.Language DefinableSubsets SetSatisfaction
open FiniteStageDefinition


/-- The reverse literal translation keeps the tested element last and the
original normalized tuple in its original order. -/
private def codedToLiteral {n : ℕ} (phi : CodedCohen.Formula (n+1)) :
    membershipLanguage.Formula (Fin n ⊕ Unit) :=
  phi.toMembership.toFormula.relabel (Sum.elim Empty.elim Fin.succToSumUnit)

private theorem realize_codedToLiteral (B : ZFSet) {n : ℕ}
    (phi : CodedCohen.Formula (n+1))
    (v : Fin n → membershipSetStructure B) (x : membershipSetStructure B) :
    (codedToLiteral phi).Realize (Sum.elim v (fun _ => x)) ↔
      phi.Realize B (Fin.snoc (fun i => (v i).val.value) x.val.value) := by
  rw [codedToLiteral,Formula.realize_relabel,BoundedFormula.realize_toFormula]
  have he : (Sum.elim v (fun _ => x) ∘ Sum.elim Empty.elim Fin.succToSumUnit) ∘ Sum.inr =
      Fin.snoc v x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.succToSumUnit]
  rw [he]
  have hh := CodedCohen.Formula.realize_toMembership B phi (Fin.snoc v x)
  have hv : ((Sum.elim v (fun _ => x) ∘ Sum.elim Empty.elim Fin.succToSumUnit) ∘ Sum.inl :
      Empty → membershipSetStructure B) = Empty.elim := Subsingleton.elim _ _
  rw [hv]
  have hxval := Fin.comp_snoc (fun z : membershipSetStructure B => z.val.value) v x
  change (fun i => ((Fin.snoc v x : Fin (n+1) → membershipSetStructure B) i).val.value) = _ at hxval
  rw [hxval] at hh
  exact hh

/-- Actual normalized parameter values, all in the same original stage. -/
noncomputable def normalizedStageParameters {H R : ZFSet} (hR : R ∈ H)
    (W : Set ℕ) (hW : realSet W ∈ H) {k : ℕ} (a : Fin k → Ordinal)
    (ha : ∀ i, (a i).toZFSet ∈ H) : Fin (k+2) → membershipSetStructure H :=
  Fin.cons ⟨⟨R⟩,hR⟩ (Fin.cons ⟨⟨realSet W⟩,hW⟩ (fun i => ⟨⟨(a i).toZFSet⟩,ha i⟩))

private theorem value_normalizedStageParameters {H R : ZFSet} (hR : R ∈ H)
    (W : Set ℕ) (hW : realSet W ∈ H) {k : ℕ} (a : Fin k → Ordinal)
    (ha : ∀ i, (a i).toZFSet ∈ H) :
    (fun i => (normalizedStageParameters hR W hW a ha i).val.value) =
      Fin.cons R (Fin.cons (realSet W) (fun i => (a i).toZFSet)) := by
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i

private theorem normalizedStageParameters_normalizedList {H R : ZFSet} (hR : R ∈ H)
    (W : Set ℕ) (hWR : realSet W ∈ R) (hW : realSet W ∈ H)
    {k : ℕ} (a : Fin k → Ordinal) (ha : ∀ i, (a i).toZFSet ∈ H) :
    NormalizedList R (List.ofFn (setAssignment H (normalizedStageParameters hR W hW a ha))) := by
  let v := normalizedStageParameters hR W hW a ha
  refine ⟨⟨by simp,?_⟩,⟨by simp,?_⟩,?_⟩
  · simp only [List.getElem_ofFn]
    rfl
  · simp only [List.getElem_ofFn]
    change realSet W ∈ R
    exact hWR
  · intro i hi
    have hval (j : Fin (k+2)) (hj : 2 ≤ j.val) : (setAssignment H v j).val.IsOrdinal := by
      revert hj
      refine Fin.cases (by simp) (fun j => ?_) j
      refine Fin.cases (by simp) (fun j _ => ?_) j
      exact ZFSet.isOrdinal_toZFSet (a j)
    simpa only [Fin.getElem_fin,List.getElem_ofFn] using
      hval ⟨i.val,by have hi' := i.isLt; simpa only [List.length_ofFn] using hi'⟩ hi

/-- An actual normalized all-raw definition produces realization of the one
fixed finite AST. No formula/property field substitutes for this witness. -/
theorem finiteStageDefinition_of_normalized_raw_definition {N R : ZFSet}
    (hN : N.IsTransitive) (hZF : membershipSetStructure N ⊨ membershipZFTheory)
    (hω : omega.value ∈ N) (hRN : R ∈ N)
    (G : membershipSetStructure N) (b : Ordinal) (hb : b.toZFSet ∈ N)
    (W : Set ℕ) (hWR : realSet W ∈ R)
    {k : ℕ} (a : Fin k → Ordinal)
    (hRH : R ∈ hierarchy (realSeed R) b) (hWH : realSet W ∈ hierarchy (realSeed R) b)
    (haH : ∀ i, (a i).toZFSet ∈ hierarchy (realSeed R) b)
    (phi : CodedCohen.Formula (k+3))
    (hDefinition : ∀ z : ZFSet,
      z ∈ G.val.value ↔ z ∈ hierarchy (realSeed R) b ∧
        phi.Realize (hierarchy (realSeed R) b)
          (Fin.snoc (Fin.cons R (Fin.cons (realSet W) (fun i => (a i).toZFSet))) z)) :
    finiteStageDefinitionFormula.Realize ![⟨⟨R⟩,hRN⟩,G] := by
  let H := hierarchy (realSeed R) b
  let v := normalizedStageParameters hRH W hWH a haH
  apply (finiteStageDefinitionFormula_iff_finite_formula hN hZF hω ⟨⟨R⟩,hRN⟩ G).mpr
  refine ⟨b,hb,k+2,codedToLiteral phi,v,
    normalizedStageParameters_normalizedList hRH W hWR hWH a haH,?_⟩
  ext z
  rw [DefinableSubsets.definableSubset,ZFSet.mem_sep,hDefinition z]
  constructor
  · rintro ⟨hz,hz',hphi⟩
    refine ⟨hz,?_⟩
    have hp := (realize_codedToLiteral H phi v ⟨⟨z⟩,hz'⟩).mp hphi
    rw [value_normalizedStageParameters hRH W hWH a haH] at hp
    exact hp
  · rintro ⟨hz,hphi⟩
    refine ⟨hz,hz,?_⟩
    apply (realize_codedToLiteral H phi v ⟨⟨z⟩,hz⟩).mpr
    rw [value_normalizedStageParameters hRH W hWH a haH]
    exact hphi

/-- Same original persistent graph realizes one fixed finite membership formula,
from the original countable transitive ZF ground and original exact real cover.
No graph-definition or graph-membership hypothesis occurs. -/
theorem canonicalGraph_realize_finiteStageDefinitionFormula_of_exact_real_cover {N R : ZFSet}
    (hNc : {x : ZFSet | x ∈ N}.Countable) (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hω : omega.value ∈ N)
    (hRN : R ∈ N) (hR : ∀ x ∈ N, x ∈ R ↔ x ⊆ omega.value)
    {I : Order.Ideal ClassicalDegree}
    (hCover : ∀ d, d ∈ I ↔ ∃ X : Set ℕ, realSet X ∈ N ∧ ClassicalDegree.ofSet X = d)
    (hI : (I : Set ClassicalDegree).Countable) (rho : I ≃o I)
    (hp : ClassicalDegree.Persistent rho) (hz : ClassicalDegree.jump ⊥ ∈ I) :
    ∃ hG : canonicalDegreeMapGraph hI rho ∈ N,
      finiteStageDefinitionFormula.Realize
        ![(⟨⟨R⟩,hRN⟩ : membershipSetStructure N),⟨⟨canonicalDegreeMapGraph hI rho⟩,hG⟩] := by
  obtain ⟨o,ho,hGo,W,hWR,k,a,ha,haN,b,hab,hb,hGH,hRH,hWH,haH,phi,hDefinition⟩ :=
    RelativePersistentGraphDefinition.exists_normalized_graph_definition_of_exact_real_cover
      hNc hN hZF hω hRN hR hCover hI rho hp hz
  have hseed := BoundedModelDefinitions.realSeed_mem hN hZF hω hRN
  have hstage := hierarchy_mem_zf hN hZF hω hseed b hb
  have hG : canonicalDegreeMapGraph hI rho ∈ N := hN _ hstage hGH
  exact ⟨hG,finiteStageDefinition_of_normalized_raw_definition hN hZF hω hRN
    ⟨⟨canonicalDegreeMapGraph hI rho⟩,hG⟩ b hb W hWR a hRH hWH haH phi hDefinition⟩

end TuringJump.Models.PersistentGraphFiniteStage
