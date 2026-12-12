import Branches.Factors

namespace Branches
open Near

private theorem errorBound {L R T x y C : Nat} (hr : 4096 ≤ R)
    (hx : R ≤ 2*x) (hy : R ≤ 2*y) (hl : 1 ≤ L)
    (eq : L*x*y+1 = R*T) (e : 4*(x+1)*(y+1) = T*C) :
    4*R < L*C ∧ L*C ≤ 4*R+24 := by
  have eq' : L*C*(x*y)+C = 4*R*(x*y)+4*R*x+4*R*y+4*R := by
    calc
      _ = (L*x*y+1)*C := by grind
      _ = R*(T*C) := by rw [eq,Nat.mul_assoc]
      _ = _ := by rw [← e]; grind
  have xy : 0 < x*y := Nat.mul_pos (by omega) (by omega)
  have u := Nat.mul_le_mul_right x hy
  have v := Nat.mul_le_mul_right y hx
  have w := Nat.mul_le_mul_right y (show 1 ≤ x by omega)
  have z' := Nat.mul_le_mul_right C hl
  have t := Nat.mul_le_mul_left R (show 1 ≤ x by omega)
  rw [Nat.mul_assoc 2] at v
  rw [Nat.mul_assoc 2,Nat.mul_comm y x] at u
  rw [Nat.mul_assoc 4 R,Nat.mul_assoc 4 R x,Nat.mul_assoc 4 R y] at eq'
  constructor
  · apply Nat.lt_of_not_ge
    intro h
    have b := Nat.mul_le_mul_right (x*y) h
    rw [Nat.mul_assoc 4 R] at b; omega
  apply Nat.le_of_mul_le_mul_right _ xy
  rw [Nat.add_mul,Nat.mul_assoc 4 R]; omega

private theorem noExtra {g R x y C s h : Nat} (hr : 4096 ≤ R) (er : R = 2^h)
    (hx : R ≤ 2*x) (hg : 1 ≤ g)
    (e : 4*(x+1)*(y+1) = 2^s*C)
    (lo : 4*R < g*x*C) (hi : g*x*C ≤ 4*R+24) : False := by
  have c : g*C ≤ 9 := by
    by_cases h1 : 10 ≤ g*C
    · have h2 := Nat.mul_le_mul_left x h1
      rw [Nat.mul_left_comm,← Nat.mul_assoc] at h2
      omega
    omega
  obtain ⟨i,u,eu,pu,ou⟩ := extract_power primeTwo (show 0 < x+1 by omega)
  have du : u ∣ 2^s*C := by
    rw [← e,eu]
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left _ _) _) _
  have hu : u ∣ C := by
    have co : u.Coprime 2 := by
      have p := Nat.gcd_pos_of_pos_left 2 pu
      have d := Nat.le_of_dvd (by decide : 0 < 2) (Nat.gcd_dvd_right u 2)
      have n : u.gcd 2 ≠ 2 := fun eq => ou (eq ▸ Nat.gcd_dvd_left _ _)
      unfold Nat.Coprime; omega
    exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.gcd_pow_right_of_gcd_eq_one co) du
  have hc : 0 < C := by
    by_cases h0 : C = 0
    · rw [h0,Nat.mul_zero] at lo; omega
    omega
  have hu' := Nat.le_of_dvd hc hu
  have hl := Nat.mul_le_mul_right C hg
  have hv := Nat.mul_le_mul_left (2^i) (show u ≤ 9 by omega)
  have d : 128 ∣ x+1 := by
    rw [eu]
    exact Nat.dvd_mul_right_of_dvd (powDvd (by omega : 2^7 ≤ 2^i)) _
  have d' : 128 ∣ R := by rw [er]; exact powDvd (by omega : 2^7 ≤ 2^h)
  have a := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd d g) C
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mul] at a
  have b := Nat.dvd_mul_left_of_dvd d' 4
  omega

private theorem dropSmall {s x y : Nat} (h : ¬8 ∣ y+1)
    (d : 2^s ∣ 4*(x+1)*(y+1)) : 2^s ∣ 16*(x+1) := by
  obtain ⟨i,z,eq,_,hz⟩ := extract_power primeTwo (show 0 < y+1 by omega)
  have l : i ≤ 2 := by
    by_cases hi : 3 ≤ i
    · exact False.elim (h (by rw [eq]; exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 hi) _))
    omega
  rw [eq,Nat.mul_comm (2^i),Nat.mul_left_comm] at d
  have v := cancelOdd hz d
  apply Nat.dvd_trans v
  rw [Nat.mul_right_comm]
  exact Nat.mul_dvd_mul (show 4*2^i ∣ 16 from
    Nat.mul_dvd_mul (Nat.dvd_refl 4) (Nat.pow_dvd_pow 2 l)) (Nat.dvd_refl _)

private theorem lock {g R T x y h s : Nat} (hr : 4096 ≤ R) (er : R = 2^h)
    (et : T = 2^s) (hx : R ≤ 2*x) (hy : R ≤ 2*y) (hg : 1 ≤ g)
    (eq : g*x*y+1 = R*T) (d : T ∣ 16*(x+1)) :
    x+1 = g*y-1 := by
  have tp : 0 < T := et.symm ▸ Nat.two_pow_pos _
  have l := Nat.mul_le_mul_right y (Nat.mul_le_mul_right x hg)
  rw [Nat.one_mul] at l
  have w := Nat.mul_le_mul hx hy
  rw [Nat.mul_mul_mul_comm 2 x 2 y] at w
  have rt : R ≤ 4*T := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < R by omega)
    rw [Nat.mul_left_comm R 4]; omega
  have dR : 1024 ∣ R := er.symm ▸ powDvd (by omega : 2^10 ≤ 2^h)
  have dT : 1024 ∣ T := et.symm ▸ powDvd (by omega : 2^10 ≤ 2^s)
  have dy : T ∣ 16*(g*y-1) := by
    have e1 := Nat.dvd_mul_right_of_dvd d (g*y)
    have e2 := Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left T R) 16
    have ep := Nat.mul_le_mul_right y hg
    have hh : 16*(x+1)*(g*y) = 16*(R*T)+16*(g*y-1) := by
      rw [← eq,Nat.mul_sub,Nat.mul_one]
      have hz : 16*(x+1)*(g*y) = 16*(g*x*y)+16*(g*y) := by grind
      rw [hz,Nat.mul_add,Nat.mul_one]
      omega
    rw [hh] at e1
    exact (Nat.dvd_add_iff_right e2).mpr e1
  have p := Nat.mul_dvd_mul (Nat.dvd_trans dT d) dy
  have y1 := Nat.mul_le_mul_right y hg
  have id : 16*(x+1)*(16*(g*y-1))+256*(x+1) = 256*(R*T)+256*(g*y-1) := by
    have h1 : g*y-1+1=g*y := by omega
    calc
      _ = 256*(x+1)*(g*y-1+1) := by grind
      _ = _ := by
        rw [h1,← eq,Nat.mul_sub,Nat.mul_one]
        have hz : 256*(x+1)*(g*y) = 256*(g*x*y)+256*(g*y) := by grind
        rw [hz,Nat.mul_add,Nat.mul_one]; omega
  have rd := Nat.dvd_mul_left_of_dvd (Nat.mul_dvd_mul dR (Nat.dvd_refl T)) 256
  have lx : x < 2*T := by
    apply Nat.lt_of_mul_lt_mul_left (a := R)
    have b := Nat.mul_le_mul_left x hy
    rw [Nat.mul_left_comm x 2] at b
    rw [Nat.mul_left_comm R,Nat.mul_comm R x]; omega
  have ly : g*y < 2*T := by
    apply Nat.lt_of_mul_lt_mul_left (a := R)
    have b := Nat.mul_le_mul_right (g*y) hx
    rw [Nat.mul_assoc,Nat.mul_left_comm x g,← Nat.mul_assoc g] at b
    rw [Nat.mul_left_comm R 2]; omega
  have cmp : ∀ a b c d m : Nat, m ∣ a → m ∣ b → a+c=b+d → c<m → d<m → c=d := by
    intro a b c d m da db e h1 h2
    have h3 := congrArg (· % m) e
    rwa [Nat.add_mod,Nat.mod_eq_zero_of_dvd da,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt h1,
        Nat.add_mod,Nat.mod_eq_zero_of_dvd db,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt h2] at h3
  have h0 := cmp _ _ _ _ _ p rd id (by omega) (by omega)
  omega

private theorem aligned {g R T x y h s : Nat} (hr : 4096 ≤ R) (er : R = 2^h)
    (et : T = 2^s) (hx : R ≤ 2*x) (hy : R ≤ 2*y) (hg : g=1 ∨ g=3)
    (px : Prime x) (py : Prime y)
    (eq : g*x*y+1 = R*T) (d : T ∣ 16*(x+1)) :
    g=3 ∧ x+2 = 3*y := by
  have e := lock hr er et hx hy (show 1 ≤ g by omega) eq d
  rcases hg with h1|h3
  · rw [h1,Nat.one_mul] at eq e
    have h3p : Prime 3 := by
      obtain ⟨z,pz,dz⟩ := prime_factor (by decide : 2 ≤ 3)
      have l := Nat.le_of_dvd (by decide : 0 < 3) dz
      have k := pz.1
      have nz : z ≠ 2 := by intro a; rw [a] at dz; omega
      exact (show z=3 by omega) ▸ pz
    have nx : ¬3 ∣ x := fun h => by have := h3p.eq_of_dvd px h; omega
    have ny : ¬3 ∣ y := fun h => by have := h3p.eq_of_dvd py h; omega
    have m : 3 ∣ x+1 := by omega
    have e2 : (x+1)^2 = 2^(h+s) := by
      rw [Nat.pow_add,← er,← et,← eq,show y=x+2 by omega]; grind
    have b := prime_of_power h3p (e := h+s) (q := 2) (by
      rw [← e2,Nat.pow_two]; exact Nat.dvd_mul_right_of_dvd m _)
    omega
  · exact ⟨h3,by rw [h3] at e; omega⟩

/-- The two-base branch forces a unique ordering and linear relation. -/
theorem rigid {g R T x y h s A i j : Nat} (hr : 4096 ≤ R) (er : R = 2^h)
    (et : T = 2^s) (hx : R ≤ 2*x) (hy : R ≤ 2*y) (hg : g=1 ∨ g=3)
    (px : Prime x) (py : Prime y) (ox : ¬ 2 ∣ x) (oy : ¬ 2 ∣ y)
    (eq : A+1 = R*T) (f : A = g*(x^i*y^j))
    (d : T ∣ 4*(x+1)*(y+1)) :
    A=x ∨ A=y ∨ (A=3*x*y ∧ (x+2=3*y ∨ y+2=3*x)) := by
  have pw : A+1 = 2^(h+s) := by rw [Nat.pow_add,← er,← et,eq]
  have pt : 1 ≤ T := et.symm ▸ Nat.two_pow_pos _
  have ha : 4096 ≤ A+1 := by have := Nat.mul_le_mul_left R pt; omega
  cases i with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at f
    exact .inr (.inl (oneBase hg py oy (by omega) (by omega) pw f))
  | succ i =>
    cases j with
    | zero =>
      rw [Nat.pow_zero,Nat.mul_one] at f
      exact .inl (oneBase hg px ox (by omega) (by omega) pw f)
    | succ j =>
      let L := g*(x^i*y^j)
      have pl : 1 ≤ L := Nat.mul_pos (by omega) (Nat.mul_pos
        (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
      have leq : A = L*x*y := by rw [f,Nat.pow_succ,Nat.pow_succ]; unfold L; ac_rfl
      obtain ⟨C,hC⟩ := d
      have eb := errorBound hr hx hy pl (leq ▸ eq : L*x*y+1 = R*T) hC
      have ni : i = 0 := by
        by_cases ip : 0 < i
        · obtain ⟨z,hz⟩ := head_dvd (p := x) ip
          have eqL : L = (g*(z*y^j))*x := by unfold L; rw [hz]; ac_rfl
          rw [eqL] at eb pl
          have pos : 1 ≤ g*(z*y^j) := by
            by_cases ez : g*(z*y^j) = 0
            · rw [ez,Nat.zero_mul] at pl; omega
            omega
          exact False.elim (noExtra hr er hx pos (et ▸ hC) eb.1 eb.2)
        omega
      have nj : j = 0 := by
        by_cases jp : 0 < j
        · obtain ⟨z,hz⟩ := head_dvd (p := y) jp
          have eqL : L = (g*(x^i*z))*y := by unfold L; rw [hz]; ac_rfl
          rw [eqL] at eb pl
          have pos : 1 ≤ g*(x^i*z) := by
            by_cases ez : g*(x^i*z) = 0
            · rw [ez,Nat.zero_mul] at pl; omega
            omega
          rw [Nat.mul_right_comm] at hC
          exact False.elim (noExtra hr er hy pos (et ▸ hC) eb.1 eb.2)
        omega
      have fa : A = g*x*y := by rw [leq,show L=g by simp [L,ni,nj]]
      rw [fa] at eq
      have dv : T ∣ 4*(x+1)*(y+1) := ⟨C,hC⟩
      have dp : 8 ∣ R := er.symm ▸ powDvd (by omega : 2^3 ≤ 2^h)
      refine .inr (.inr ?_)
      by_cases u : 8 ∣ y+1
      · have v : ¬ 8 ∣ x+1 := by
          intro w
          have dd := Nat.dvd_mul_right_of_dvd dp T
          rw [← eq,Nat.mul_assoc] at dd
          have dx := Nat.dvd_mul_right_of_dvd w y
          rw [Nat.add_mul,Nat.one_mul] at dx
          rcases hg with rfl|rfl <;> omega
        rw [Nat.mul_right_comm] at dv
        rw [Nat.mul_right_comm] at eq
        obtain ⟨e3,h3⟩ := aligned hr er et hy hx hg py px eq
          (by rw [et] at dv ⊢; exact dropSmall v dv)
        exact ⟨by rw [fa,e3],.inr h3⟩
      obtain ⟨e3,h3⟩ := aligned hr er et hx hy hg px py eq
        (by rw [et] at dv ⊢; exact dropSmall u dv)
      exact ⟨by rw [fa,e3],.inl h3⟩

end Branches
