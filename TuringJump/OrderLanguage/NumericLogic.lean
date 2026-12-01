module

public import TuringJump.OrderLanguage.ComputationTerms

/-! # Finite natural-number logic compiled through actual computation graphs -/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language

/-- A finite formula with natural bound variables, fixed total operations,
and unary/binary predicate slots. Quantification binds the last variable. -/
inductive NumericFormula (ι υ ρ : Type) : ℕ → Type
  | falsum {n} : NumericFormula ι υ ρ n
  | equal {n} (t u : ComputationTerm ι (Fin n)) : NumericFormula ι υ ρ n
  | unary {n} (i : υ) (t : ComputationTerm ι (Fin n)) : NumericFormula ι υ ρ n
  | binary {n} (i : ρ) (t u : ComputationTerm ι (Fin n)) : NumericFormula ι υ ρ n
  | imp {n} (φ ψ : NumericFormula ι υ ρ n) : NumericFormula ι υ ρ n
  | all {n} (φ : NumericFormula ι υ ρ (n+1)) : NumericFormula ι υ ρ n

namespace NumericFormula

def Realize {ι υ ρ : Type} (F : ι → ℕ → ℕ) (U : υ → ℕ → Prop)
    (B : ρ → ℕ → ℕ → Prop) : {n : ℕ} → NumericFormula ι υ ρ n → (Fin n → ℕ) → Prop
  | _, .falsum, _ => False
  | _, .equal t u, a => ComputationTerm.eval 0 F Nat.pair a t = ComputationTerm.eval 0 F Nat.pair a u
  | _, .unary i t, a => U i (ComputationTerm.eval 0 F Nat.pair a t)
  | _, .binary i t u, a => B i (ComputationTerm.eval 0 F Nat.pair a t) (ComputationTerm.eval 0 F Nat.pair a u)
  | _, .imp φ ψ, a => Realize F U B φ a → Realize F U B ψ a
  | _, .all φ, a => ∀ x, Realize F U B φ (Fin.snoc a x)

def graphBinding {γ : Type} {n k : ℕ} (i : Fin k) :
    (γ ⊕ (Fin n ⊕ Unit)) → ((γ ⊕ Fin n) ⊕ Fin k) :=
  Sum.elim (fun g => Sum.inl (Sum.inl g))
    (Sum.elim (fun j => Sum.inl (Sum.inr j)) (fun _ => Sum.inr i))

def quantifierBinding {γ : Type} (n : ℕ) :
    (γ ⊕ Fin (n+1)) → ((γ ⊕ Fin n) ⊕ Unit) :=
  Sum.elim (fun g => Sum.inl (Sum.inl g))
    (Fin.lastCases (Sum.inr ()) (fun j => Sum.inl (Sum.inr j)))

/-- Every graph value is bound; no operation symbols are added to the target. -/
noncomputable def compile {γ ι υ ρ : Type} (z : γ)
    (domain : Language.order.Formula (γ ⊕ Unit))
    (ops : ι → Language.order.Formula (γ ⊕ Fin 2))
    (pair : Language.order.Formula (γ ⊕ Fin 3))
    (unary : υ → Language.order.Formula (γ ⊕ Unit))
    (binary : ρ → Language.order.Formula (γ ⊕ Fin 2)) :
    {n : ℕ} → NumericFormula ι υ ρ n → Language.order.Formula (γ ⊕ Fin n)
  | _, .falsum => ⊥
  | _, .equal t u =>
    (((ComputationTerm.graph z ops pair t).relabel (graphBinding (0 : Fin 2)) ⊓
      (ComputationTerm.graph z ops pair u).relabel (graphBinding (1 : Fin 2))) ⊓
      (Term.var (Sum.inr (0 : Fin 2))).equal (Term.var (Sum.inr 1))).iExs (Fin 2)
  | _, .unary i t =>
    ((ComputationTerm.graph z ops pair t).relabel (graphBinding (0 : Fin 1)) ⊓
      (unary i).relabel (Sum.elim (fun g => Sum.inl (Sum.inl g))
        (fun _ => Sum.inr (0 : Fin 1)))).iExs (Fin 1)
  | _, .binary i t u =>
    (((ComputationTerm.graph z ops pair t).relabel (graphBinding (0 : Fin 2)) ⊓
      (ComputationTerm.graph z ops pair u).relabel (graphBinding (1 : Fin 2))) ⊓
      (binary i).relabel (Sum.map Sum.inl id)).iExs (Fin 2)
  | _, .imp φ ψ => (compile z domain ops pair unary binary φ).imp
      (compile z domain ops pair unary binary ψ)
  | n, .all φ =>
    ((domain.relabel (Sum.map Sum.inl id)).imp
      ((compile z domain ops pair unary binary φ).relabel (quantifierBinding n))).iAlls Unit

private theorem graphBinding_realize {γ ι : Type} {M : Type*} [Language.order.Structure M]
    (z : γ) (ops : ι → Language.order.Formula (γ ⊕ Fin 2))
    (pair : Language.order.Formula (γ ⊕ Fin 3)) (w : γ → M) (E : ℕ → M)
    (hE : Function.Injective E) (hz : w z = E 0) (F : ι → ℕ → ℕ)
    (ho : ∀ i a, (ops i).Realize (Sum.elim w a) ↔
      ∃ b : Fin 2 → ℕ, (∀ j, a j = E (b j)) ∧ b 1 = F i (b 0))
    (hp : ∀ a, pair.Realize (Sum.elim w a) ↔
      ∃ b : Fin 3 → ℕ, (∀ j, a j = E (b j)) ∧ b 2 = Nat.pair (b 0) (b 1))
    {n k : ℕ} (t : ComputationTerm ι (Fin n)) (a : Fin n → ℕ) (b : Fin k → M) (i : Fin k) :
    ((ComputationTerm.graph z ops pair t).relabel (graphBinding i)).Realize
      (Sum.elim (Sum.elim w (E ∘ a)) b) ↔ b i = E (ComputationTerm.eval 0 F Nat.pair a t) := by
  rw [Formula.realize_relabel]
  have he : Sum.elim (Sum.elim w (E ∘ a)) b ∘ graphBinding i =
      Sum.elim w (Sum.elim (E ∘ a) (fun _ => b i)) := by
    funext j
    rcases j with j | (j | j) <;> rfl
  rw [he]
  exact ComputationTerm.realize_graph_on z ops pair w E hE hz F Nat.pair ho hp t a (b i)

private theorem unary_valuation {γ : Type} {M : Type*} {n : ℕ}
    (w : γ → M) (a : Fin n → M) (b : Fin 1 → M) :
    Sum.elim (Sum.elim w a) b ∘
      Sum.elim (fun g => Sum.inl (Sum.inl g)) (fun _ : Unit => Sum.inr (0 : Fin 1)) =
      Sum.elim w (fun _ : Unit => b 0) := by
  funext i
  cases i <;> rfl

private theorem binary_valuation {γ κ : Type} {M : Type*} {n : ℕ}
    (w : γ → M) (a : Fin n → M) (b : κ → M) :
    Sum.elim (Sum.elim w a) b ∘ Sum.map Sum.inl id = Sum.elim w b := by
  funext i
  cases i <;> rfl

private theorem quantifier_valuation {γ : Type} {M : Type*} {n : ℕ}
    (w : γ → M) (E : ℕ → M) (a : Fin n → ℕ) (x : ℕ) :
    Sum.elim (Sum.elim w (E ∘ a)) (fun _ => E x) ∘ quantifierBinding n =
      Sum.elim w (E ∘ Fin.snoc a x) := by
  funext i
  cases i with
  | inl => rfl
  | inr j =>
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [quantifierBinding]

/-- Exact finite compilation over any actual standard natural domain and actual
operation/predicate templates. The target still has just one binary relation. -/
theorem realize_compile {γ ι υ ρ : Type} {M : Type*} [Language.order.Structure M]
    (z : γ) (domain : Language.order.Formula (γ ⊕ Unit))
    (ops : ι → Language.order.Formula (γ ⊕ Fin 2))
    (pair : Language.order.Formula (γ ⊕ Fin 3))
    (unary : υ → Language.order.Formula (γ ⊕ Unit))
    (binary : ρ → Language.order.Formula (γ ⊕ Fin 2))
    (w : γ → M) (E : ℕ → M) (hE : Function.Injective E) (hz : w z = E 0)
    (F : ι → ℕ → ℕ) (U : υ → ℕ → Prop) (B : ρ → ℕ → ℕ → Prop)
    (hd : ∀ x, domain.Realize (Sum.elim w (fun _ => x)) ↔ ∃ n, x = E n)
    (ho : ∀ i a, (ops i).Realize (Sum.elim w a) ↔
      ∃ b : Fin 2 → ℕ, (∀ j, a j = E (b j)) ∧ b 1 = F i (b 0))
    (hp : ∀ a, pair.Realize (Sum.elim w a) ↔
      ∃ b : Fin 3 → ℕ, (∀ j, a j = E (b j)) ∧ b 2 = Nat.pair (b 0) (b 1))
    (hu : ∀ i x, (unary i).Realize (Sum.elim w (fun _ => E x)) ↔ U i x)
    (hb : ∀ i x y, (binary i).Realize (Sum.elim w ![E x,E y]) ↔ B i x y)
    {n : ℕ} (φ : NumericFormula ι υ ρ n) (a : Fin n → ℕ) :
    (compile z domain ops pair unary binary φ).Realize (Sum.elim w (E ∘ a)) ↔
      Realize F U B φ a := by
  have hg {n k : ℕ} (t : ComputationTerm ι (Fin n)) (a : Fin n → ℕ)
      (b : Fin k → M) (i : Fin k) := graphBinding_realize z ops pair w E hE hz F ho hp t a b i
  induction φ with
  | falsum => rfl
  | equal t u =>
    simp only [compile,Formula.realize_iExs,Formula.realize_inf,hg,
      Formula.realize_equal,Term.realize_var,Sum.elim_inr]
    constructor
    · rintro ⟨b,⟨ht,hu⟩,he⟩
      exact hE (ht.symm.trans (he.trans hu))
    · intro h
      exact ⟨![E (ComputationTerm.eval 0 F Nat.pair a t),
        E (ComputationTerm.eval 0 F Nat.pair a u)],⟨rfl,rfl⟩,congrArg E h⟩
  | unary i t =>
    simp only [compile,Formula.realize_iExs,Formula.realize_inf,hg,
      Formula.realize_relabel,unary_valuation]
    constructor
    · rintro ⟨b,ht,hp⟩
      rw [ht] at hp
      exact (hu i _).mp hp
    · intro h
      exact ⟨fun _ => E (ComputationTerm.eval 0 F Nat.pair a t),rfl,(hu i _).mpr h⟩
  | binary i t u =>
    simp only [compile,Formula.realize_iExs,Formula.realize_inf,hg,
      Formula.realize_relabel,binary_valuation]
    constructor
    · rintro ⟨b,⟨ht,hu⟩,hp⟩
      have he : b = ![E (ComputationTerm.eval 0 F Nat.pair a t),
          E (ComputationTerm.eval 0 F Nat.pair a u)] := by
        funext j
        fin_cases j <;> assumption
      rw [he] at hp
      exact (hb i _ _).mp hp
    · intro h
      exact ⟨![E (ComputationTerm.eval 0 F Nat.pair a t),
        E (ComputationTerm.eval 0 F Nat.pair a u)],⟨rfl,rfl⟩,(hb i _ _).mpr h⟩
  | imp φ ψ ihφ ihψ =>
    simp only [compile,Formula.realize_imp,ihφ,ihψ,Realize]
  | @all n φ ih =>
    simp only [compile,Formula.realize_iAlls,Formula.realize_imp,
      Formula.realize_relabel,binary_valuation]
    constructor
    · intro h x
      apply (ih (a := Fin.snoc a x)).mp
      rw [← quantifier_valuation w E a x]
      exact h (fun _ => E x) ((hd (E x)).mpr ⟨x,rfl⟩)
    · intro h b hdom
      obtain ⟨x,hx⟩ := (hd (b ())).mp (by simpa using hdom)
      have he : b = (fun _ => E x) := by funext i; cases i; exact hx
      rw [he,quantifier_valuation]
      exact (ih (a := Fin.snoc a x)).mpr (h x)

/-- Enlarge the binary predicate alphabet without changing numeric syntax. -/
def mapBinary {ι υ ρ τ : Type} (f : ρ → τ) :
    {n : ℕ} → NumericFormula ι υ ρ n → NumericFormula ι υ τ n
  | _, .falsum => .falsum
  | _, .equal t u => .equal t u
  | _, .unary i t => .unary i t
  | _, .binary i t u => .binary (f i) t u
  | _, .imp φ ψ => .imp (mapBinary f φ) (mapBinary f ψ)
  | _, .all φ => .all (mapBinary f φ)

theorem realize_mapBinary {ι υ ρ τ : Type} (f : ρ → τ)
    (F : ι → ℕ → ℕ) (U : υ → ℕ → Prop) (B : τ → ℕ → ℕ → Prop)
    {n : ℕ} (φ : NumericFormula ι υ ρ n) (a : Fin n → ℕ) :
    Realize F U B (mapBinary f φ) a ↔ Realize F U (B ∘ f) φ a := by
  induction φ with
  | falsum => rfl
  | equal => rfl
  | unary => rfl
  | binary => rfl
  | imp φ ψ ihφ ihψ => simp only [mapBinary,Realize,ihφ,ihψ]
  | all φ ih => simp only [mapBinary,Realize,ih]

end NumericFormula
end TuringJump.OrderLanguage
