module

public import TuringJump.Models.Definability.Name
public import TuringJump.Models.SetForcing.Equivariance

/-! Definable-subset names indexed by active children. Active children
transform under the raw-name action; the double-union bound used by the
broad-bound construction need not do so. -/

@[expose] public section
namespace TuringJump.Models.DefinabilityName
open CodedCohen (Formula)
open SetForcing

variable {P Q : ZFSet} [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]

/-- Exactly the actual child names at original condition labels. -/
noncomputable def activeChildren (sigma : ZFSet) : ZFSet :=
  (CodedCohen.nameChildBound sigma).sep fun rho =>
    ∃ r : CodedCondition P, ZFSet.pair rho r.val ∈ sigma

omit [Preorder (CodedCondition P)] in
theorem mem_activeChildren (sigma rho : ZFSet) :
    rho ∈ activeChildren (P := P) sigma ↔
      ∃ r : CodedCondition P, ZFSet.pair rho r.val ∈ sigma := by
  rw [activeChildren,ZFSet.mem_sep]
  exact and_iff_right_of_imp fun ⟨r,hr⟩ => CodedCohen.mem_nameChildBound_of_pair_mem hr

omit [Preorder (CodedCondition P)] in
theorem activeChildren_mem_model {M sigma rho : ZFSet} (hM : M.IsTransitive)
    (hs : sigma ∈ M) (hr : rho ∈ activeChildren (P := P) sigma) : rho ∈ M := by
  obtain ⟨r,hr⟩ := (mem_activeChildren sigma rho).mp hr
  exact codeSubname_mem_of_transitive hM hs ⟨r.val,hr⟩


abbrev EquivariantCode (sigma : ZFSet) :=
  Σ n : ℕ, Formula (n+1) × (Fin n → activeChildren (P := P) sigma)

/-- The actual alternative constructor uses active children for the finite
parameter tuple and retains the original forcing-membership guards. -/
noncomputable def equivariantDefName (S : Set ZFSet) (sigma : ZFSet) : ZFSet := by
  letI := codedCondition_small P
  exact ZFSet.range fun c : {c : EquivariantCode (P := P) sigma × CodedCondition P //
      ∀ i, ForcesMem c.2 (c.1.2.2 i).val sigma} =>
    ZFSet.pair (candidate (P := P) S c.val.1.2.1
      (fun i => (c.val.1.2.2 i).val) sigma) c.val.2.val

theorem pair_mem_equivariantDefName (S : Set ZFSet) (sigma rho : ZFSet) (p : CodedCondition P) :
    ZFSet.pair rho p.val ∈ equivariantDefName (P := P) S sigma ↔
      ∃ n : ℕ, ∃ phi : Formula (n+1), ∃ v : Fin n → activeChildren (P := P) sigma,
        (∀ i, ForcesMem p (v i).val sigma) ∧
        candidate (P := P) S phi (fun i => (v i).val) sigma = rho := by
  let := codedCondition_small P
  rw [equivariantDefName,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨n,phi,v⟩,q⟩,hc⟩,he⟩
    obtain ⟨hr,hq⟩ := ZFSet.pair_inj.mp he
    have hqp : q = p := CodedCondition.ext hq
    subst q
    exact ⟨n,phi,v,hc,hr⟩
  · rintro ⟨n,phi,v,hv,he⟩
    exact ⟨⟨(⟨n,phi,v⟩,p),hv⟩,congrArg (fun r => ZFSet.pair r p.val) he⟩

private theorem common_forcing_membership
    {M : ZFSet} (F : Order.PFilter (CodedCondition P))
    (hTruth : LogicalTruth M F) {n : ℕ} (v : Fin n → ZFSet)
    {sigma : ZFSet} (hs : sigma ∈ M) (hv : ∀ i, v i ∈ M)
    (hmem : ∀ i, codedNameEval {q | q ∈ genericFilterSet P F} (v i) ∈
      codedNameEval {q | q ∈ genericFilterSet P F} sigma) :
    ∃ p ∈ F, ∀ i, ForcesMem p (v i) sigma := by
  induction n with
  | zero => obtain ⟨p,hp⟩ := F.nonempty; exact ⟨p,hp,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨p,hp,hpv⟩ := ih (fun i => v i.castSucc) (fun i => hv i.castSucc)
      (fun i => hmem i.castSucc)
    have ht := hTruth (.mem (0 : Fin 2) 1) ![v (Fin.last n),sigma]
      (by intro i; fin_cases i <;> simp [hv,hs])
    obtain ⟨q,hq,hqv⟩ := ht.mpr (by simpa [Formula.Realize] using hmem (Fin.last n))
    obtain ⟨r,hr,hrp,hrq⟩ := F.directed p hp q hq
    refine ⟨r,hr,?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact forcesMem_mono hrq hqv
    · exact forcesMem_mono hrp (hpv j)

/-- Exact valuation with genuine finite parameters of the evaluated set,
including zero parameters and the empty evaluated base. -/
theorem mem_eval_equivariantDefName {M : ZFSet} (hM : M.IsTransitive)
    (F : Order.PFilter (CodedCondition P)) (hTruth : LogicalTruth M F)
    {sigma : ZFSet} (hs : sigma ∈ M) (x : ZFSet) :
    let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
    let B := codedNameEval G sigma
    x ∈ codedNameEval G (equivariantDefName (P := P) {a | a ∈ M} sigma) ↔
      ∃ n : ℕ, ∃ phi : Formula (n+1), ∃ v : Fin n → B,
        (B.sep fun y => phi.Realize B (Fin.snoc (fun i => (v i).val) y)) = x := by
  classical
  intro G B
  constructor
  · intro hx
    obtain ⟨rho,q,hpair,hqG,he⟩ := (mem_codedNameEval G _ x).mp hx
    obtain ⟨p,hp,rfl⟩ := (mem_genericFilterSet P F q).mp hqG
    obtain ⟨n,phi,v,hguard,hcandidate⟩ := (pair_mem_equivariantDefName _ sigma rho p).mp hpair
    have hvM : ∀ i, (v i).val ∈ M := fun i => activeChildren_mem_model hM hs (v i).property
    have hvB : ∀ i, codedNameEval G (v i).val ∈ B := by
      intro i
      exact (hTruth (.mem (0 : Fin 2) 1) ![(v i).val,sigma]
        (by intro j; fin_cases j <;> simp [hvM,hs])).mp ⟨p,hp,hguard i⟩
    refine ⟨n,phi,(fun i => ⟨codedNameEval G (v i).val,hvB i⟩),?_⟩
    have hc := eval_candidate hM F hTruth phi (fun i => (v i).val) hvM hs
    dsimp only at hc
    rw [hcandidate,he] at hc
    exact hc.symm
  · rintro ⟨n,phi,v,hx⟩
    have hn : ∀ i : Fin n, ∃ rho : activeChildren (P := P) sigma,
        codedNameEval G rho.val = (v i).val := by
      intro i
      obtain ⟨rho,r,hr,hrG,he⟩ := (mem_codedNameEval G sigma (v i).val).mp (v i).property
      obtain ⟨p,_hp,hpval⟩ := (mem_genericFilterSet P F r).mp hrG
      have hpair : ZFSet.pair rho p.val ∈ sigma := hpval.symm ▸ hr
      exact ⟨⟨rho,(mem_activeChildren sigma rho).mpr ⟨p,hpair⟩⟩,he⟩
    choose names hnames using hn
    have hvM : ∀ i, (names i).val ∈ M := fun i => activeChildren_mem_model hM hs (names i).property
    have hvB : ∀ i, codedNameEval G (names i).val ∈ B := by
      intro i
      rw [hnames i]
      exact (v i).property
    obtain ⟨p,hp,hguard⟩ := common_forcing_membership F hTruth
      (fun i => (names i).val) hs hvM hvB
    have hc := eval_candidate hM F hTruth phi (fun i => (names i).val) hvM hs
    dsimp only at hc
    have hfun : codedNameEval G ∘ (fun i => (names i).val) = (fun i => (v i).val) :=
      funext hnames
    rw [hfun,hx] at hc
    exact (mem_codedNameEval G _ x).mpr
      ⟨candidate (P := P) {a | a ∈ M} phi (fun i => (names i).val) sigma,p.val,
        (pair_mem_equivariantDefName _ _ _ p).mpr ⟨n,phi,names,hguard,rfl⟩,
        (filterCode_mem_iff F p).mpr hp,hc⟩

/-- The active-child constructor evaluates to the definable-subset operation. -/
theorem eval_equivariantDefName {M : ZFSet} (hM : M.IsTransitive)
    (F : Order.PFilter (CodedCondition P)) (hTruth : LogicalTruth M F)
    {sigma : ZFSet} (hs : sigma ∈ M) :
    let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
    codedNameEval G (equivariantDefName (P := P) {a | a ∈ M} sigma) =
      DefinableSubsets.defSubsets (codedNameEval G sigma) := by
  intro G
  apply ZFSet.ext
  intro x
  exact (mem_eval_equivariantDefName hM F hTruth hs x).trans
    (mem_defSubsets_iff_coded (codedNameEval G sigma) x).symm


end TuringJump.Models.DefinabilityName
