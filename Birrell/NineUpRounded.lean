module

public import Birrell.NineUpChecks

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
open Lat Five Box
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096


theorem strip_rounds : Rounds 0.386 0.08658 0.02 0.782914 2.954 :=
  rounds_of_box (exactPoint 386000000000000 (by norm_num [K]))
    (exactPoint 86580000000000 (by norm_num [K]))
    (exactPoint 20000000000000 (by norm_num [K]))
    (exactPoint 782914000000000 (by norm_num [K]))
    (exactPoint 2954000000000000 (by norm_num [K])) (by decide +kernel)

theorem strip_line {d : ℕ} (hd : 2 ≤ d) : PlaneLine d 0.386 0.782914 2.954 :=
  strip_rounds.line hd

theorem design3_rounds : Rounds 0.4 0.075 0.0068 0.782435 6.028 :=
  rounds_of_box (exactPoint 400000000000000 (by norm_num [K]))
    (exactPoint 75000000000000 (by norm_num [K]))
    (exactPoint 6800000000000 (by norm_num [K]))
    (exactPoint 782435000000000 (by norm_num [K]))
    (exactPoint 6028000000000000 (by norm_num [K])) (by decide +kernel)

theorem design3_line {d : ℕ} (hd : 2 ≤ d) : PlaneLine d 0.4 0.782435 6.028 :=
  design3_rounds.line hd

theorem design8_rounds : Rounds 0.4 0.078 0.0119 0.782595 4.057 :=
  rounds_of_box (exactPoint 400000000000000 (by norm_num [K]))
    (exactPoint 78000000000000 (by norm_num [K]))
    (exactPoint 11900000000000 (by norm_num [K]))
    (exactPoint 782595000000000 (by norm_num [K]))
    (exactPoint 4057000000000000 (by norm_num [K])) (by decide +kernel)

theorem design8_line {d : ℕ} (hd : 2 ≤ d) : PlaneLine d 0.4 0.782595 4.057 :=
  design8_rounds.line hd

end
end Birrell.Nine
