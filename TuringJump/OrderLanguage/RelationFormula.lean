module

public import TuringJump.Coding.Antichain

/-! A finite pure-order compiler for the relation template. Parameters are variables, not constant
symbols. The semantic realization theorem assumes the specified antichains. -/

public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language

/-- The parameters `b,q` and two codes for each of `Cᵢ,Eᵢ,S`. -/
abbrev RelationParams (n : ℕ) := Fin 2 ⊕ (Fin (2 * n + 1) × Fin 2)

abbrev relationC (n : ℕ) (i : Fin n) : Fin (2 * n + 1) := ⟨i, by omega⟩
abbrev relationE (n : ℕ) (i : Fin n) : Fin (2 * n + 1) := ⟨n + i, by omega⟩
abbrev relationS (n : ℕ) : Fin (2 * n + 1) := ⟨2 * n, by omega⟩

private def leF {α : Type*} (a b : α) : Language.order.Formula α :=
  (Term.var (Sum.inl a)).le (Term.var (Sum.inl b))

private def antiF {α : Type*} (q a b y : α) : Language.order.Formula α :=
  antiFormula.relabel (fun i => if i = 0 then q else if i = 1 then a
    else if i = 2 then b else y)

private def supF {α : Type*} (a b c : α) : Language.order.Formula α :=
  joinFormula.relabel (fun i => if i = 0 then a else if i = 1 then b else c)

/-- Least upper bound of a finite tuple, including the empty tuple. -/
noncomputable def finiteJoinFormula {α : Type*} {n : ℕ} (v : Fin n → α) (z : α) :
    Language.order.Formula α :=
  Formula.iInf (fun i => leF (v i) z) ⊓
    ((Formula.iInf (fun i => leF (Sum.inl (v i)) (Sum.inr ()))) |>.imp
      (leF (Sum.inl z) (Sum.inr ()))).iAlls Unit

variable {M : Type*} [SemilatticeSup M] [OrderBot M]
  [Language.order.Structure M] [Language.order.OrderedStructure M]

omit [OrderBot M] in
private theorem realize_leF {α : Type*} (a b : α) (w : α → M) :
    (leF a b).Realize w ↔ w a ≤ w b := by simp [leF, Formula.Realize]

/-- The empty tuple denotes bottom by its least-element property. -/
theorem realize_finiteJoinFormula {α : Type*} {n : ℕ} (v : Fin n → α) (z : α)
    (w : α → M) :
    (finiteJoinFormula v z).Realize w ↔ w z = Finset.univ.sup (fun i => w (v i)) := by
  simp only [finiteJoinFormula, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_iAlls, Formula.realize_imp, realize_leF, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨hu, hl⟩
    exact le_antisymm (hl (fun _ => Finset.univ.sup (fun i => w (v i)))
      (fun i => Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)))
      (Finset.sup_le (fun i _ => hu i))
  · rintro h
    rw [h]
    exact ⟨fun i => Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i),
      fun u hu => Finset.sup_le (fun i _ => hu i)⟩

/-- Witness variables: the tuple `v`, the joins `xᵢ ⊔ vᵢ`, and their finite join. -/
private abbrev Witnesses (n : ℕ) := Fin n ⊕ (Fin n ⊕ Unit)

/-- Uniform finite syntax in the pure order language, with `4*n+4` parameters. -/
noncomputable def relationFormula (n : ℕ) :
    Language.order.Formula (Fin n ⊕ RelationParams n) := by
  let x (i : Fin n) : (Fin n ⊕ RelationParams n) ⊕ Witnesses n := Sum.inl (Sum.inl i)
  let p (j : RelationParams n) : (Fin n ⊕ RelationParams n) ⊕ Witnesses n :=
    Sum.inl (Sum.inr j)
  let v (i : Fin n) : (Fin n ⊕ RelationParams n) ⊕ Witnesses n := Sum.inr (Sum.inl i)
  let e (i : Fin n) : (Fin n ⊕ RelationParams n) ⊕ Witnesses n :=
    Sum.inr (Sum.inr (Sum.inl i))
  let s : (Fin n ⊕ RelationParams n) ⊕ Witnesses n := Sum.inr (Sum.inr (Sum.inr ()))
  let a (j : Fin (2*n+1)) (y) := antiF (p (Sum.inl 1))
    (p (Sum.inr (j,0))) (p (Sum.inr (j,1))) y
  exact ((Formula.iInf (fun i => leF (x i) (p (Sum.inl 0)) ⊓
    (a (relationC n i) (v i) ⊓ (supF (x i) (v i) (e i) ⊓
      a (relationE n i) (e i))))) ⊓
    (finiteJoinFormula v s ⊓ a (relationS n) s)).iExs (Witnesses n)


end TuringJump.OrderLanguage

namespace TuringJump.ClassicalDegree
open FirstOrder FirstOrder.Language OrderLanguage

private theorem realize_antiF {α : Type*} (q a b y : α) (w : α → ClassicalDegree) :
    (OrderLanguage.antiF q a b y).Realize w ↔
      Coding.AntichainCode (w q) (w a) (w b) (w y) := by
  simp [OrderLanguage.antiF, Coding.AntichainCode, Coding.NewCommon, Function.comp_def]

private theorem realize_supF {α : Type*} (a b c : α) (w : α → ClassicalDegree) :
    (OrderLanguage.supF a b c).Realize w ↔ w c = w a ⊔ w b := by
  simpa [OrderLanguage.supF, Function.comp_def] using
    (realize_joinFormula (fun i : Fin 3 => w (if i = 0 then a else if i = 1 then b else c)))

/-- Exact semantics of the syntax compiler, before realizing any prescribed codes. -/
theorem realize_relationFormula (n : ℕ) (x : Fin n → ClassicalDegree)
    (p : RelationParams n → ClassicalDegree) :
    (relationFormula n).Realize (Sum.elim x p) ↔
      ∃ v : Fin n → ClassicalDegree,
        (∀ i, x i ≤ p (Sum.inl 0) ∧
          Coding.AntichainCode (p (Sum.inl 1))
            (p (Sum.inr (relationC n i, 0))) (p (Sum.inr (relationC n i, 1))) (v i) ∧
          Coding.AntichainCode (p (Sum.inl 1))
            (p (Sum.inr (relationE n i, 0))) (p (Sum.inr (relationE n i, 1)))
            (x i ⊔ v i)) ∧
        Coding.AntichainCode (p (Sum.inl 1))
          (p (Sum.inr (relationS n, 0))) (p (Sum.inr (relationS n, 1)))
          (Finset.univ.sup v) := by
  simp only [relationFormula, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iInf, OrderLanguage.realize_leF, realize_antiF, realize_supF,
    realize_finiteJoinFormula, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨w, hw, hs, ha⟩
    refine ⟨fun i => w (Sum.inl i), ?_, ?_⟩
    · intro i
      obtain ⟨hb, hc, he, hd⟩ := hw i
      exact ⟨hb, hc, he ▸ hd⟩
    · exact hs ▸ ha
  · rintro ⟨v, hv, hs⟩
    refine ⟨Sum.elim v (Sum.elim (fun i => x i ⊔ v i)
      (fun _ => Finset.univ.sup v)), ?_, rfl, hs⟩
    intro i
    exact ⟨(hv i).1, (hv i).2.1, rfl, (hv i).2.2⟩

end TuringJump.ClassicalDegree
