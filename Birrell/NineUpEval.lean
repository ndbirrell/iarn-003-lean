module

public import Birrell.NineUpBox

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine.Box
open Lat Five
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096


def test (a b : Band) := a.ok && b.ok && decide (a.hi < b.lo)
def posB (a : Band) := a.ok && decide (0 < a.lo)

def latB (a : Band) := mul a (root (sub (int 2) (mul a a)))
def szB (a : Band) :=
  let s := sub (int 1) (mul (int 3) (latB a))
  sub (int 1) (quot (mul s s) (int 16))
def jb (a : Band) := add (pt 500000000000000) (quot (root (quot (szB a) (int 3))) (int 2))
def gb (a : Band) :=
  let f := sub (int 1) (mul (int 3) (latB a))
  let d := sub (mul (int 2) (jb a)) (int 1)
  quot (mul f (sub (int 1) (mul a a)))
    (mul (mul (int 16) d) (root (sub (int 2) (mul a a))))
def ab (γ a h : Band) :=
  let g := gb a
  add (add (sub (jb a) (mul g a)) (quot (mul g g) (mul (int 4) γ)))
    (quot (mul g h) (root (int 3)))
def bb (a h : Band) :=
  add (add (pt 1520000000000000) (quot (gb a) (int 2)))
    (quot (gb a) (mul h (root (int 3))))
def joinB (a b : Band) := add a (mul b (pt 5000000000000))
def umaxB :=
  let z := quot (int 1) (int 3)
  root (sub (int 1) (root (sub (int 1) (mul z z))))

theorem h1 : Holds (int 1) 1 := by simpa using number 1
theorem h2 : Holds (int 2) 2 := by norm_num [Holds,int,K,pt]
theorem h3 : Holds (int 3) 3 := by norm_num [Holds,int,K,pt]
theorem h4 : Holds (int 4) 4 := by norm_num [Holds,int,K,pt]
theorem h16 : Holds (int 16) 16 := by norm_num [Holds,int,K,pt]
theorem hhalf : Holds (pt 500000000000000) (1/2) := exactPoint _ (by norm_num [K])
theorem h152 : Holds (pt 1520000000000000) 1.52 := exactPoint _ (by norm_num [K])

variable {a b g h : Band} {x y γ r : ℝ}

theorem hlat (p : Holds a x) : Holds (latB a) (lat x) :=
  times p (sqrt (minus h2 (sqr p)))
theorem hsz (p : Holds a x) : Holds (szB a) (sz (lat x)) :=
  minus h1 (div (sqr (minus h1 (times h3 (hlat p)))) h16)
theorem hj (p : Holds a x) : Holds (jb a) (J x) :=
  plus hhalf (div (sqrt (div (hsz p) h3)) h2)
theorem hg (p : Holds a x) : Holds (gb a) (slope x) :=
  div (times (minus h1 (times h3 (hlat p))) (minus h1 (sqr p)))
    (times (times h16 (minus (times h2 (hj p)) h1)) (sqrt (minus h2 (sqr p))))
theorem ha (q : Holds g γ) (p : Holds a x) (t : Holds h r) : Holds (ab g a h) (ia γ x r) :=
  plus (plus (minus (hj p) (times (hg p) p)) (div (sqr (hg p)) (times h4 q)))
    (div (times (hg p) t) (sqrt h3))
theorem hb (p : Holds a x) (t : Holds h r) : Holds (bb a h) (ib x r) :=
  plus (plus h152 (div (hg p) h2)) (div (hg p) (times t (sqrt h3)))
theorem hu : Holds umaxB umax :=
  sqrt (minus h1 (sqrt (minus h1 (sqr (div h1 h3)))))

def checks (g a h : Band) :=
  posB g && posB a && test a umaxB && posB h &&
    test (ab g a h) (int 1) && test (pt 1625000000000000) (bb a h) &&
    test (pt 795510000000000) (joinB (ab g a h) (bb a h))

end
end Birrell.Nine.Box
