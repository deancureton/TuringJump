module

public import TuringJump.Cohen.ProductGeneric
public import TuringJump.Cohen.Insertion.Alignment
public import TuringJump.Computability.TailReduction
public import TuringJump.Degrees.Computable

/-! Generic insertion masks consume arbitrarily much source and filler data.
These facts normalize finite conditions along the original supplied generic. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump

private theorem finite_setReducible (A : Set ℕ) {S : Set ℕ} (hS : S.Finite) :
    SetReducible S A := by
  classical
  obtain ⟨N,hN⟩ := hS.bddAbove
  have hr : SetReducible S ∅ := setReducible_of_agree_above S ∅ (N+1) (by
    intro n hn
    constructor
    · intro hm
      have := hN hm
      omega
    · simp)
  have he : SetReducible ∅ A := by
    rw [setReducible_iff_computableIn]
    simpa only [show characteristic ∅ = (fun _ : ℕ => 0) from funext characteristic_empty] using
      (ComputableIn.const (0 : ℕ) : ComputableIn {oracle A} (fun _ : ℕ => 0))
  exact hr.trans he

theorem CohenGeneric.infinite {A G : Set ℕ} (h : CohenGeneric A G) : G.Infinite := by
  intro hf
  exact h.finiteHaltingGeneric.not_setReducible (finite_setReducible A hf)

theorem CohenGeneric.compl_infinite {A G : Set ℕ} (h : CohenGeneric A G) : Gᶜ.Infinite := by
  intro hf
  have hr : SetReducible G Gᶜ := by simpa only [compl_compl] using SetReducible.compl Gᶜ
  exact h.finiteHaltingGeneric.not_setReducible (hr.trans (finite_setReducible A hf))

namespace CohenInsertion

theorem cohenGeneric_oddStream {A G : Set ℕ} (h : TuringJump.CohenGeneric A G) :
    TuringJump.CohenGeneric A (oddPart G) := by
  rw [← setJoin_evenPart_oddPart G] at h
  exact h.join_right

theorem oddMask_infinite_of_generic {A G : Set ℕ} (h : TuringJump.CohenGeneric A G) :
    (oddMask (setReal G)).Infinite := by
  have he : oddMask (setReal G) = oddPart G := by
    ext n
    simp [oddMask,setReal,oddPart]
  rw [he]
  exact (cohenGeneric_oddStream h).infinite

theorem oddMask_compl_infinite_of_generic {A G : Set ℕ} (h : TuringJump.CohenGeneric A G) :
    (oddMask (setReal G))ᶜ.Infinite := by
  have he : oddMask (setReal G) = oddPart G := by
    ext n
    simp [oddMask,setReal,oddPart]
  rw [he]
  exact (cohenGeneric_oddStream h).compl_infinite

theorem prefixCount_not (G : ℕ → Bool) (n : ℕ) :
    prefixCount (fun i => !(G i)) n = n - prefixCount G n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hl := prefixCount_le G n
    rw [prefixCount_succ,prefixCount_succ,ih]
    cases G (2*n+1) <;> simp
    omega

theorem prefixZeros_mono (G : ℕ → Bool) : Monotone (fun n => n-prefixCount G n) := by
  intro m n hmn
  simpa only [← prefixCount_not] using prefixCount_mono (fun i => !(G i)) hmn

/-- Both consumption counters cover arbitrary finite constraints on the same supplied generic
oracle; no alternate oracle is selected. -/
theorem exists_consumption_bound {A G : Set ℕ} (h : TuringJump.CohenGeneric A G)
    (l s f : ℕ) : ∃ n, l ≤ n ∧ s ≤ prefixCount (setReal G) n ∧ f ≤ n-prefixCount (setReal G) n := by
  obtain ⟨a,ha,hac⟩ := exists_rank (oddMask_infinite_of_generic h) s
  have hz : (oddMask (fun i => !(setReal G i))).Infinite := by
    have he : oddMask (fun i => !(setReal G i)) = (oddMask (setReal G))ᶜ := by
      ext n
      cases hb : setReal G (2*n+1) <;> simp [oddMask,hb]
    rw [he]
    exact oddMask_compl_infinite_of_generic h
  obtain ⟨b,hb,hbc⟩ := exists_rank hz f
  rw [prefixCount_not] at hbc
  let n := max l (max a b)
  have han : a ≤ n := (le_max_left a b).trans (le_max_right l (max a b))
  have hbn : b ≤ n := (le_max_right a b).trans (le_max_right l (max a b))
  exact ⟨n,le_max_left _ _,hac ▸ prefixCount_mono (setReal G) han,
    hbc ▸ prefixZeros_mono (setReal G) hbn⟩

namespace InputConstraint

/-- Every realized finite condition has an aligned extension realized by the
unchanged original source and generic oracle. -/
theorem exists_aligned_realizing_extension {A G : Set ℕ} (hG : TuringJump.CohenGeneric A G)
    {p : InputConstraint} {X : ℕ → Bool} (hp : p.Realizes X (setReal G)) :
    ∃ q : InputConstraint, q.Extends p ∧ q.Aligned ∧ q.Realizes X (setReal G) := by
  obtain ⟨n,hm,hs,hf⟩ := exists_consumption_bound hG p.mask.length p.source.length p.filler.length
  exact ⟨along X (setReal G) n,along_extends hp hm hs hf,
    along_aligned _ _ _,along_realizes _ _ _⟩

end InputConstraint
end CohenInsertion
end TuringJump
