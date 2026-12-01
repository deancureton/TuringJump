module

public import TuringJump.Coding.DegreeFamilies.Representatives
public import TuringJump.Coding.Paired.Realization
public import TuringJump.Degrees.OrderLanguage
public import TuringJump.OrderLanguage.AntichainFormula
public import TuringJump.Degrees.Computable

/-! # The minimal common-witness antichain predicate

The order-theoretic characterization below is separated from the paired-forcing
realization. A positive witness predicate is not assumed to be upward closed.
-/

@[expose] public section

namespace TuringJump.Coding

open ClassicalDegree

/-- A common lower bound newly available from the two joins with y. -/
def NewCommon (g₀ g₁ y : ClassicalDegree) : Prop :=
  ∃ z : ClassicalDegree, z ≤ g₀ ⊔ y ∧ z ≤ g₁ ⊔ y ∧ ¬ z ≤ y

/-- Minimality is tested below y, not by an unsupported upward-closure claim. -/
def AntichainCode (q g₀ g₁ y : ClassicalDegree) : Prop :=
  y ≤ q ∧ NewCommon g₀ g₁ y ∧
    ∀ w : ClassicalDegree, w ≤ y → NewCommon g₀ g₁ w → y ≤ w

@[simp] theorem newCommon_ofSet_iff (G₀ G₁ Y : Set Nat) :
    NewCommon (ofSet G₀) (ofSet G₁) (ofSet Y) ↔
      ∃ Z : Set Nat, SetReducible Z (setJoin G₀ Y) ∧
        SetReducible Z (setJoin G₁ Y) ∧ ¬ SetReducible Z Y := by
  constructor
  · rintro ⟨z,hz⟩
    induction z using Quotient.inductionOn with
    | h Z => exact ⟨Z,hz⟩
  · rintro ⟨Z,hZ⟩
    exact ⟨ofSet Z,hZ⟩

/-- Positive witnesses on S and the precise negative recovery clause identify
S as the minimal witness degrees. This is only the elementary order argument;
its paired-forcing premises must be realized separately. -/
theorem antichainCode_iff_of_positive_negative
    (S : Set ClassicalDegree) (q g₀ g₁ : ClassicalDegree)
    (hS : IsAntichain (· ≤ ·) S) (hbound : ∀ a ∈ S, a ≤ q)
    (hpositive : ∀ a ∈ S, NewCommon g₀ g₁ a)
    (hnegative : ∀ y : ClassicalDegree, y ≤ q → NewCommon g₀ g₁ y →
      ∃ a ∈ S, a ≤ y) (y : ClassicalDegree) :
    AntichainCode q g₀ g₁ y ↔ y ∈ S := by
  constructor
  · rintro ⟨hy,hnew,hminimal⟩
    obtain ⟨a,ha,hay⟩ := hnegative y hy hnew
    have hya := hminimal a hay (hpositive a ha)
    exact le_antisymm hay hya ▸ ha
  · intro hy
    refine ⟨hbound y hy,hpositive y hy,?_⟩
    intro w hwy hw
    obtain ⟨a,ha,haw⟩ := hnegative w (le_trans hwy (hbound y hy)) hw
    have hay : a = y := by
      by_contra hn
      exact hS ha hy hn (le_trans haw hwy)
    exact hay ▸ haw

/-- The legitimate empty antichain has an explicit trivial pair of parameters. -/
theorem antichainCode_empty (q y : ClassicalDegree) :
    ¬ AntichainCode q ⊥ ⊥ y := by
  rintro ⟨_,⟨z,hz,_,hn⟩,_⟩
  exact hn (by simpa using hz)

/-- Paired forcing and actual introreducible representatives realize the
antichain parameters from the original bounded countable antichain. -/
theorem exists_antichain_code (S : Set ClassicalDegree) (q : ClassicalDegree)
    (hcount : S.Countable) (hS : IsAntichain (· ≤ ·) S)
    (hbound : ∀ a ∈ S, a ≤ q) :
    ∃ g₀ g₁ : ClassicalDegree, ∀ y : ClassicalDegree,
      AntichainCode q g₀ g₁ y ↔ y ∈ S := by
  classical
  by_cases hne : S.Nonempty
  · induction q using Quotient.inductionOn with | h B =>
    obtain ⟨A,hrange,hA,hAB,hintro⟩ :=
      exists_infinite_introreducible_representatives B S hcount hne hbound
    obtain ⟨G₀,G₁,hpositive,hnegative⟩ :=
      PairedCondition.exists_paired_realization A hA hintro B
    refine ⟨ofSet G₀,ofSet G₁,antichainCode_iff_of_positive_negative S (ofSet B)
      (ofSet G₀) (ofSet G₁) hS hbound ?_ ?_⟩
    · intro a ha
      rw [← hrange] at ha
      obtain ⟨k,rfl⟩ := ha
      exact (newCommon_ofSet_iff G₀ G₁ (A k)).mpr (hpositive k)
    · intro y hy hnew
      induction y using Quotient.inductionOn with | h Y =>
      obtain ⟨Z,hZ₀,hZ₁,hZ⟩ := (newCommon_ofSet_iff G₀ G₁ Y).mp hnew
      by_contra hn
      have havoid : ∀ k, ¬ SetReducible (A k) Y := by
        intro k hk
        apply hn
        exact ⟨ofSet (A k),hrange ▸ Set.mem_range_self k,hk⟩
      exact hZ (hnegative Y hy havoid Z hZ₀ hZ₁)
  · refine ⟨⊥,⊥,fun y => ?_⟩
    constructor
    · intro h
      exact False.elim (antichainCode_empty q y h)
    · intro hy
      exact False.elim (hne ⟨y,hy⟩)

/-- The actual pure-order formula denotes the elementary antichain predicate. -/
@[simp] theorem realize_antiFormula (v : Fin 4 → ClassicalDegree) :
    OrderLanguage.antiFormula.Realize v ↔ AntichainCode (v 0) (v 1) (v 2) (v 3) :=
  OrderLanguage.realize_antiFormula v

/-- One fixed formula codes every bounded countable antichain by actual
parameters; no antichain-coding object is supplied as a hypothesis. -/
theorem exists_antichain_formula_parameters (S : Set ClassicalDegree) (q : ClassicalDegree)
    (hcount : S.Countable) (hS : IsAntichain (· ≤ ·) S)
    (hbound : ∀ a ∈ S, a ≤ q) :
    ∃ g₀ g₁ : ClassicalDegree, ∀ y : ClassicalDegree,
      OrderLanguage.antiFormula.Realize
        (fun i : Fin 4 => if i=0 then q else if i=1 then g₀ else if i=2 then g₁ else y) ↔ y ∈ S := by
  obtain ⟨g₀,g₁,hg⟩ := exists_antichain_code S q hcount hS hbound
  refine ⟨g₀,g₁,fun y => ?_⟩
  simpa only [realize_antiFormula,Fin.isValue,ite_true,ite_false,show (1:Fin 4) ≠ 0 by decide,
    show (2:Fin 4) ≠ 0 by decide,show (2:Fin 4) ≠ 1 by decide,
    show (3:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 1 by decide,show (3:Fin 4) ≠ 2 by decide] using hg y

end TuringJump.Coding
