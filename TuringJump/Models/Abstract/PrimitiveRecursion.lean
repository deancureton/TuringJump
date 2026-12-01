module

public import TuringJump.Coding.Abstract.FiniteGraphs
public import TuringJump.Coding.Abstract.ComputationOperations

/-! Actual primitive recursion histories in arbitrary standard membership models. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models
open FirstOrder FirstOrder.Language Coding Coding.MembershipSyntax
open Coding.AbstractDefinableGraphs Coding.AbstractFiniteGraphs

/-- The actual numerical recursion used by the primitive-code `prec` constructor. -/
def primitiveRecursionValue (B S : ℕ → ℕ) (a n : ℕ) : ℕ :=
  Nat.rec (B a) (fun k prev => S (Nat.pair a (Nat.pair k prev))) n

/-- The numerical recursion agrees definitionally with the existing evaluator. -/
theorem primitiveRecursionValue_eq_eval (g : ℕ → ℕ) (c d : PrimitiveCode) (i : ℕ) :
    primitiveRecursionValue (PrimitiveCode.eval g c) (PrimitiveCode.eval g d)
      (Nat.unpair i).1 (Nat.unpair i).2 = PrimitiveCode.eval g (.prec c d) i := rfl

/-- One history transition. The five witnesses are the old value, successor
index, inner pair, outer pair, and new value.
All witnesses used by the computation are explicitly numeric. -/
noncomputable def precStepFormula {α : Type} (ω z A M s a n hist : α) :
    membershipLanguage.Formula α := by
  let l : α → (α ⊕ Fin 1) ⊕ Fin 5 := Sum.inl ∘ Sum.inl
  let k : (α ⊕ Fin 1) ⊕ Fin 5 := Sum.inl (Sum.inr 0)
  let v : Fin 5 → (α ⊕ Fin 1) ⊕ Fin 5 := Sum.inr
  exact ((memFormula (Sum.inr 0) (Sum.inl n)).imp
    (((Formula.iInf (fun i : Fin 5 => memFormula (v i) (l ω))) ⊓
      (setSuccessorFormula k (v 1) ⊓
      (selectionFormula (l hist) k (v 0) ⊓
      (numericPairingFormula (l ω) (l z) (l A) (l M) k (v 0) (v 2) ⊓
      (numericPairingFormula (l ω) (l z) (l A) (l M) (l a) (v 2) (v 3) ⊓
      (selectionFormula (l s) (v 3) (v 4) ⊓
       selectionFormula (l hist) (v 1) (v 4))))))).iExs (Fin 5))).iAlls (Fin 1)

/-- Finite first-order history formula. The four outer witnesses are the
decoded parameter, length, successor length, and actual finite history graph. -/
noncomputable def precHistoryFormula {α : Type} (ω z A M b s input output : α) :
    membershipLanguage.Formula α := by
  let l : α → α ⊕ Fin 4 := Sum.inl
  let t : Fin 4 → α ⊕ Fin 4 := Sum.inr
  exact (memFormula input ω ⊓ memFormula output ω) ⊓
    (((memFormula (t 0) (l ω) ⊓ memFormula (t 1) (l ω)) ⊓
      (memFormula (t 2) (l ω) ⊓
      (numericPairingFormula (l ω) (l z) (l A) (l M) (t 0) (t 1) (l input) ⊓
      (setSuccessorFormula (t 1) (t 2) ⊓
      (functionOnFormula (t 2) (l ω) (t 3) ⊓
      (((memFormula (Sum.inr 0) (Sum.inl (l ω)) ⊓
        (selectionFormula (Sum.inl (l b)) (Sum.inl (t 0)) (Sum.inr 0) ⊓
         selectionFormula (Sum.inl (t 3)) (Sum.inl (l z)) (Sum.inr 0))).iExs (Fin 1)) ⊓
      (precStepFormula (l ω) (l z) (l A) (l M) (l s) (t 0) (t 1) (t 3) ⊓
       selectionFormula (t 3) (t 1) (l output))))))))).iExs (Fin 4)

section
-- Membership interpretations on this fixed carrier are intentionally arbitrary.
set_option linter.concreteInstances false
variable [membershipLanguage.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
include hR

private def PairR (ω z A M x y p : ℕ) : Prop :=
  (numericPairingFormula (0 : Fin 7) 1 2 3 4 5 6).Realize ![ω,z,A,M,x,y,p]

private theorem pair_semantics {α : Type} (ω z A M x y p : α) (w : α → ℕ) :
    (numericPairingFormula ω z A M x y p).Realize w ↔
      PairR (w ω) (w z) (w A) (w M) (w x) (w y) (w p) := by
  simp only [PairR,numericPairingFormula,Formula.realize_inf,Formula.realize_sup,
    Formula.realize_iInf,Formula.realize_iExs,Models.memFormula_semantics hR,
    successorFormula_model R hR,ternarySelectionFormula_model R hR]
  rfl

private def StepR (ω z A M s a n hist : ℕ) : Prop :=
  ∀ k, R k n → ∃ v : Fin 5 → ℕ, (∀ i, R (v i) ω) ∧
    (∀ u, R u (v 1) ↔ u = k ∨ R u k) ∧
    SelectionR R hist k (v 0) ∧ PairR ω z A M k (v 0) (v 2) ∧
    PairR ω z A M a (v 2) (v 3) ∧ SelectionR R s (v 3) (v 4) ∧
    SelectionR R hist (v 1) (v 4)

private theorem step_semantics {α : Type} (ω z A M s a n hist : α) (w : α → ℕ) :
    (precStepFormula ω z A M s a n hist).Realize w ↔
      StepR R (w ω) (w z) (w A) (w M) (w s) (w a) (w n) (w hist) := by
  simp only [precStepFormula,Formula.realize_iAlls,Formula.realize_imp,
    Formula.realize_iExs,Formula.realize_inf,Formula.realize_iInf,
    Models.memFormula_semantics hR,successorFormula_model R hR,
    selectionFormula_semantics hR,pair_semantics R hR,Function.comp_def,
    Sum.elim_inl,Sum.elim_inr]
  constructor
  · intro hs k hk
    exact hs (fun _ => k) hk
  · intro hs k hk
    exact hs (k 0) hk

private def HistoryR (ω z A M b s input output : ℕ) : Prop :=
  (R input ω ∧ R output ω) ∧ ∃ t : Fin 4 → ℕ,
    (R (t 0) ω ∧ R (t 1) ω) ∧ R (t 2) ω ∧
    PairR ω z A M (t 0) (t 1) input ∧
    (∀ u, R u (t 2) ↔ u = t 1 ∨ R u (t 1)) ∧
    (∀ x, R x (t 2) → ∃! y, R y ω ∧ SelectionR R (t 3) x y) ∧
    (∃ y, R y ω ∧ SelectionR R b (t 0) y ∧ SelectionR R (t 3) z y) ∧
    StepR R ω z A M s (t 0) (t 1) (t 3) ∧ SelectionR R (t 3) (t 1) output

private theorem history_semantics {α : Type} (ω z A M b s input output : α) (w : α → ℕ) :
    (precHistoryFormula ω z A M b s input output).Realize w ↔
      HistoryR R (w ω) (w z) (w A) (w M) (w b) (w s) (w input) (w output) := by
  simp only [precHistoryFormula,Formula.realize_inf,Formula.realize_iExs,
    Models.memFormula_semantics hR,pair_semantics R hR,
    successorFormula_model R hR,functionOnFormula_semantics R hR,
    selectionFormula_semantics hR,step_semantics R hR]
  constructor
  · rintro ⟨hg,t,ht,hl,hp,hs,hf,⟨y,hy⟩,hstep,hout⟩
    exact ⟨hg,t,ht,hl,hp,hs,hf,⟨y 0,hy⟩,hstep,hout⟩
  · rintro ⟨hg,t,ht,hl,hp,hs,hf,⟨y,hy⟩,hstep,hout⟩
    exact ⟨hg,t,ht,hl,hp,hs,hf,⟨fun _ => y,hy⟩,hstep,hout⟩

private theorem pair_numerals {ω z A M : ℕ} {f : ℕ → ℕ}
    (h : StandardOmegaWitness R ω z f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y)
    (hLiteral : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,A,M])
    (n j k : ℕ) : PairR ω z A M (f n) (f j) (f k) ↔ k = Nat.pair n j := by
  have hg := numericPairingFormula_model R hR (0 : Fin 4) 1 2 3 ![ω,z,A,M]
    h hExt hLiteral ![f n,f j,f k]
  rw [pair_semantics R hR] at hg
  change PairR ω z A M (f n) (f j) (f k) ↔ _ at hg
  constructor
  · intro hp
    obtain ⟨t,ht,hp⟩ := hg.mp hp
    have h0 := h.2.2.2.1 (ht 0)
    have h1 := h.2.2.2.1 (ht 1)
    have h2 := h.2.2.2.1 (ht 2)
    simpa only [← h0,← h1,← h2] using hp
  · intro hp
    exact hg.mpr ⟨![n,j,k],fun i => by fin_cases i <;> rfl,hp⟩

private theorem history_sound {ω z A M b s : ℕ} {f : ℕ → ℕ}
    (h : StandardOmegaWitness R ω z f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y)
    (hLiteral : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,A,M])
    (B S : ℕ → ℕ)
    (hB : ∀ i j, SelectionR R b (f i) (f j) ↔ j = B i)
    (hS : ∀ i j, SelectionR R s (f i) (f j) ↔ j = S i)
    (i j : ℕ) (hh : HistoryR R ω z A M b s (f i) (f j)) :
    j = primitiveRecursionValue B S (Nat.unpair i).1 (Nat.unpair i).2 := by
  obtain ⟨_,t,⟨ha,hn⟩,hl,hp,hs,hfun,⟨y,hy,hby,h0y⟩,hstep,hout⟩ := hh
  obtain ⟨a,ha⟩ := (h.2.2.2.2.2 _).mp ha
  obtain ⟨n,hn⟩ := (h.2.2.2.2.2 _).mp hn
  obtain ⟨l,hl⟩ := (h.2.2.2.2.2 _).mp hl
  have hi := (pair_numerals R hR h hExt hLiteral a n i).mp (by rw [ha,hn]; exact hp)
  have hl' : l = n+1 := (h.successor_iff R hR hExt n l).mp
    ((successorFormula_model R hR (0 : Fin 2) 1 ![f n,f l]).mpr
      (by change ∀ u, R u (f l) ↔ u = f n ∨ R u (f n)
          rw [hl,hn]; exact hs))
  have hmem (k : ℕ) : R (f k) ω := (h.2.2.2.2.2 _).mpr ⟨k,rfl⟩
  have unique (k : ℕ) (hk : k ≤ n) (v w : ℕ)
      (hv : R v ω ∧ SelectionR R (t 3) (f k) v)
      (hw : R w ω ∧ SelectionR R (t 3) (f k) w) : v = w := by
    have hkl : R (f k) (t 2) := by
      rw [← hl,hl']; exact (h.mem_numerals R hR k (n+1)).mpr (by omega)
    obtain ⟨u,_,hu⟩ := hfun (f k) hkl
    exact (hu v hv).trans (hu w hw).symm
  have hval : ∀ k, k ≤ n → SelectionR R (t 3) (f k)
      (f (primitiveRecursionValue B S a k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨v,hv⟩ := (h.2.2.2.2.2 _).mp hy
      have ev : v = B a := (hB a v).mp (by rw [ha,hv]; exact hby)
      change SelectionR R (t 3) (f 0) (f (B a))
      rw [h.2.2.1,← ev,hv]
      exact h0y
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      obtain ⟨v,hv,hvs,hvh,hvp,hva,hsv,hvn⟩ := hstep (f k)
        (by rw [← hn]; exact (h.mem_numerals R hR k n).mpr hk')
      have ht : ∀ q, ∃ r, f r = v q := fun q => (h.2.2.2.2.2 _).mp (hv q)
      choose u hu using ht
      have eu0 : u 0 = primitiveRecursionValue B S a k := h.2.2.2.1
        (unique k (by omega) _ _ ⟨hmem _,by rw [hu 0]; exact hvh⟩ ⟨hmem _,ih (by omega)⟩)
      have eu1 : u 1 = k+1 := (h.successor_iff R hR hExt k (u 1)).mp
        ((successorFormula_model R hR (0 : Fin 2) 1 ![f k,f (u 1)]).mpr
          (by rw [hu 1]; exact hvs))
      have eu2 := (pair_numerals R hR h hExt hLiteral k (u 0) (u 2)).mp
        (by rw [hu 0,hu 2]; exact hvp)
      have eu3 := (pair_numerals R hR h hExt hLiteral a (u 2) (u 3)).mp
        (by rw [ha,hu 2,hu 3]; exact hva)
      have eu4 := (hS (u 3) (u 4)).mp (by rw [hu 3,hu 4]; exact hsv)
      have ev4 : u 4 = primitiveRecursionValue B S a (k+1) := by
        simpa only [primitiveRecursionValue] using
          (eu4.trans (congrArg S (eu3.trans (congrArg (Nat.pair a)
            (eu2.trans (congrArg (Nat.pair k) eu0))))))
      rw [← hu 1,← hu 4,eu1,ev4] at hvn
      exact hvn
  have hj := h.2.2.2.1 (unique n (by omega) (f j) _ ⟨hmem j,by rw [hn]; exact hout⟩
    ⟨hmem _,hval n (by omega)⟩)
  simpa only [hi,Nat.unpair_pair] using hj

private theorem history_complete (hmodel : ℕ ⊨ membershipTheory)
    {ω z A M b s : ℕ} {f : ℕ → ℕ}
    (h : StandardOmegaWitness R ω z f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y)
    (hLiteral : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,A,M])
    (B S : ℕ → ℕ)
    (hB : ∀ i j, SelectionR R b (f i) (f j) ↔ j = B i)
    (hS : ∀ i j, SelectionR R s (f i) (f j) ↔ j = S i)
    (a n : ℕ) : HistoryR R ω z A M b s (f (Nat.pair a n))
      (f (primitiveRecursionValue B S a n)) := by
  let V := primitiveRecursionValue B S a
  obtain ⟨g,hg,hvals⟩ := exists_numericPrefixGraph R hR hmodel h (n+1)
    (fun k => V k.val)
  have hv (k : ℕ) (hk : k ≤ n) : SelectionR R g (f k) (f (V k)) :=
    hvals ⟨k,by omega⟩
  have hmem (k : ℕ) : R (f k) ω := (h.2.2.2.2.2 _).mpr ⟨k,rfl⟩
  refine ⟨⟨hmem _,hmem _⟩,![f a,f n,f (n+1),g],⟨hmem _,hmem _⟩,hmem _,
    (pair_numerals R hR h hExt hLiteral a n _).mpr rfl,?_,?_,?_,?_,hv n (by omega)⟩
  · exact (successorFormula_model R hR (0 : Fin 2) 1 ![f n,f (n+1)]).mp
      (h.2.2.2.2.1 n)
  · exact (functionOnFormula_semantics R hR (0 : Fin 3) 1 2 ![f (n+1),ω,g]).mp hg
  · refine ⟨f (B a),hmem _,(hB a _).mpr rfl,?_⟩
    change SelectionR R g z (f (B a))
    rw [← h.2.2.1]
    exact hv 0 (by omega)
  · intro k hk
    obtain ⟨r,hr,rfl⟩ := (h.mem_finite R hR n k).mp hk
    let p := Nat.pair r (V r)
    let q := Nat.pair a p
    refine ⟨![f (V r),f (r+1),f p,f q,f (S q)],?_,?_,hv r (by omega),
      (pair_numerals R hR h hExt hLiteral r (V r) p).mpr rfl,
      (pair_numerals R hR h hExt hLiteral a p q).mpr rfl,(hS q _).mpr rfl,?_⟩
    · intro i; fin_cases i <;> exact hmem _
    · exact (successorFormula_model R hR (0 : Fin 2) 1 ![f r,f (r+1)]).mp
        (h.2.2.2.2.1 r)
    · exact hv (r+1) (by omega)


/-- Actual primitive recursion graph on all of omega in any represented standard
full membership model. Only the original base and step graph objects are given;
replacement is applied to the fixed finite-history formula proved total above. -/
theorem exists_primitiveRecursionGraph (hmodel : ℕ ⊨ membershipTheory)
    {ω z A M b s : ℕ} {f : ℕ → ℕ}
    (h : StandardOmegaWitness R ω z f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y)
    (hLiteral : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,A,M])
    (B S : ℕ → ℕ)
    (hB : ∀ i j, SelectionR R b (f i) (f j) ↔ j = B i)
    (hS : ∀ i j, SelectionR R s (f i) (f j) ↔ j = S i) :
    ∃ g, (functionGraphFormula (0 : Fin 2) 1).Realize ![ω,g] ∧
      (∀ i j, SelectionR R g (f i) (f j) ↔
        j = primitiveRecursionValue B S (Nat.unpair i).1 (Nat.unpair i).2) ∧
      (∀ x y, SelectionR R g x y ↔ ∃ i, x = f i ∧
        y = f (primitiveRecursionValue B S (Nat.unpair i).1 (Nat.unpair i).2)) := by
  let w : Fin 6 → ℕ := ![ω,z,A,M,b,s]
  let phi : membershipLanguage.Formula (Fin 6 ⊕ Fin 2) :=
    precHistoryFormula (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (Sum.inl 3)
      (Sum.inl 4) (Sum.inl 5) (Sum.inr 0) (Sum.inr 1)
  let V := fun i => primitiveRecursionValue B S (Nat.unpair i).1 (Nat.unpair i).2
  have hphi (i j : ℕ) : phi.Realize (Sum.elim w ![f i,f j]) ↔ j = V i := by
    rw [history_semantics R hR]
    change HistoryR R ω z A M b s (f i) (f j) ↔ j = V i
    constructor
    · exact history_sound R hR h hExt hLiteral B S hB hS i j
    · intro hj
      have hh := history_complete R hR hmodel h hExt hLiteral B S hB hS
        (Nat.unpair i).1 (Nat.unpair i).2
      change j = primitiveRecursionValue B S (Nat.unpair i).1 (Nat.unpair i).2 at hj
      simpa only [Nat.pair_unpair,← hj] using hh
  have hmem (i : ℕ) : R (f i) ω := (h.2.2.2.2.2 _).mpr ⟨i,rfl⟩
  have hfun : ∀ x, R x (w 0) → ∃! y, R y (w 0) ∧
      phi.Realize (Sum.elim w ![x,y]) := by
    intro x hx
    obtain ⟨i,rfl⟩ := (h.2.2.2.2.2 _).mp hx
    refine ⟨f (V i),⟨hmem _,(hphi i (V i)).mpr rfl⟩,?_⟩
    rintro y ⟨hy,hpy⟩
    obtain ⟨j,rfl⟩ := (h.2.2.2.2.2 _).mp hy
    exact congrArg f ((hphi i j).mp hpy)
  obtain ⟨g,hg,_,hfg⟩ := exists_definableGraph hR hmodel phi w hfun
  refine ⟨g,hfg,?_,?_⟩
  · intro i j
    exact (hg (f i) (f j)).trans (by
      change (R (f i) ω ∧ R (f j) ω ∧ phi.Realize (Sum.elim w ![f i,f j])) ↔ _
      simp only [hmem,true_and,hphi,V])
  · intro x y
    constructor
    · intro hxy
      obtain ⟨hx,hy,hp⟩ := (hg x y).mp hxy
      obtain ⟨i,rfl⟩ := (h.2.2.2.2.2 _).mp hx
      obtain ⟨j,rfl⟩ := (h.2.2.2.2.2 _).mp hy
      exact ⟨i,rfl,congrArg f ((hphi i j).mp hp)⟩
    · rintro ⟨i,rfl,rfl⟩
      exact (hg _ _).mpr ⟨hmem _,hmem _,(hphi i (V i)).mpr rfl⟩

end
end TuringJump.Models
