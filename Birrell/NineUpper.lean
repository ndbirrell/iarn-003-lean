module

public import Birrell.NineUpRounded
public import Birrell.NineUpWindow

@[expose] public section
set_option autoImplicit false
namespace Birrell.Nine
open Lat Five Box
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096


theorem upper25 : UpperWindow 0.000025 0.00816 1.016 :=
  window_correct (exactPoint 25000000000 (by norm_num [K])) (exactPoint 8160000000000 (by norm_num [K]))
    (exactPoint 1016000000000000 (by norm_num [K])) (by norm_num) (by norm_num) (by decide +kernel)

theorem exclude25 : Exclusion 0.000025 0.00816 := upper25.cert

theorem upper50 : UpperWindow 0.00005 0.00739 0.582 :=
  window_correct (exactPoint 50000000000 (by norm_num [K])) (exactPoint 7390000000000 (by norm_num [K]))
    (exactPoint 582000000000000 (by norm_num [K])) (by norm_num) (by norm_num) (by decide +kernel)

theorem exclude50 : Exclusion 0.00005 0.00739 := upper50.cert

theorem upper100 : UpperWindow 0.0001 0.00621 0.269 :=
  window_correct (exactPoint 100000000000 (by norm_num [K])) (exactPoint 6210000000000 (by norm_num [K]))
    (exactPoint 269000000000000 (by norm_num [K])) (by norm_num) (by norm_num) (by decide +kernel)

theorem exclude100 : Exclusion 0.0001 0.00621 := upper100.cert

theorem upper200 : UpperWindow 0.0002 0.00436 0.199 :=
  window_correct (exactPoint 200000000000 (by norm_num [K])) (exactPoint 4360000000000 (by norm_num [K]))
    (exactPoint 199000000000000 (by norm_num [K])) (by norm_num) (by norm_num) (by decide +kernel)

theorem exclude200 : Exclusion 0.0002 0.00436 := upper200.cert

theorem upper300 : UpperWindow 0.0003 0.00279 1.816 :=
  window_correct (exactPoint 300000000000 (by norm_num [K])) (exactPoint 2790000000000 (by norm_num [K]))
    (exactPoint 1816000000000000 (by norm_num [K])) (by norm_num) (by norm_num) (by decide +kernel)

theorem exclude300 : Exclusion 0.0003 0.00279 := upper300.cert

theorem upper400 : UpperWindow 0.0004 0.00138 1.014 :=
  window_correct (exactPoint 400000000000 (by norm_num [K])) (exactPoint 1380000000000 (by norm_num [K]))
    (exactPoint 1014000000000000 (by norm_num [K])) (by norm_num) (by norm_num) (by decide +kernel)

theorem exclude400 : Exclusion 0.0004 0.00138 := upper400.cert

theorem upper500 : UpperWindow 0.0005 0.00006 1.313 :=
  window_correct (exactPoint 500000000000 (by norm_num [K])) (exactPoint 60000000000 (by norm_num [K]))
    (exactPoint 1313000000000000 (by norm_num [K])) (by norm_num) (by norm_num) (by decide +kernel)

theorem exclude500 : Exclusion 0.0005 0.00006 := upper500.cert

end
end Birrell.Nine
