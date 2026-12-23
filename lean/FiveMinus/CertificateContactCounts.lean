module

public import FiveMinus.CertificateContactCounts000
public import FiveMinus.CertificateContactCounts001
public import FiveMinus.CertificateContactCounts002
public import FiveMinus.CertificateContactCounts003
public import FiveMinus.CertificateContactCounts004
public import FiveMinus.CertificateContactCounts005
public import FiveMinus.CertificateContactCounts006
public import FiveMinus.CertificateContactCounts007
public import FiveMinus.CertificateContactCounts008
public import FiveMinus.CertificateContactCounts009
public import FiveMinus.CertificateContactCounts010
public import FiveMinus.CertificateContactCounts011
public import FiveMinus.CertificateContactCounts012
public import FiveMinus.CertificateContactCounts013
public import FiveMinus.CertificateContactCounts014
public import FiveMinus.CertificateContactCounts015
public import FiveMinus.CertificateContactCounts016
public import FiveMinus.CertificateContactCounts017
public import FiveMinus.CertificateContactCounts018
public import FiveMinus.CertificateContactCounts019
public import FiveMinus.CertificateContactCounts020
public import FiveMinus.CertificateContactCounts021
public import FiveMinus.CertificateContactCounts022
public import FiveMinus.CertificateContactCounts023
public import FiveMinus.CertificateContactCounts024

@[expose] public section

/-! A checked cache of the patch contact sets. -/

namespace FiveMinus.Certificate

set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def cachedContactCounts (mask : ℕ) : ℕ := match mask with
  | 0 => contactCount0
  | 7 => contactCount7
  | 28 => contactCount28
  | 31 => contactCount31
  | 48 => contactCount48
  | 55 => contactCount55
  | 60 => contactCount60
  | 63 => contactCount63
  | 224 => contactCount224
  | 231 => contactCount231
  | 240 => contactCount240
  | 247 => contactCount247
  | 252 => contactCount252
  | 255 => contactCount255
  | 896 => contactCount896
  | 903 => contactCount903
  | 924 => contactCount924
  | 927 => contactCount927
  | 944 => contactCount944
  | 951 => contactCount951
  | 956 => contactCount956
  | 959 => contactCount959
  | 992 => contactCount992
  | 999 => contactCount999
  | 1008 => contactCount1008
  | 1015 => contactCount1015
  | 1020 => contactCount1020
  | 1023 => contactCount1023
  | 3584 => contactCount3584
  | 3591 => contactCount3591
  | 3612 => contactCount3612
  | 3615 => contactCount3615
  | 3632 => contactCount3632
  | 3639 => contactCount3639
  | 3644 => contactCount3644
  | 3647 => contactCount3647
  | 3808 => contactCount3808
  | 3815 => contactCount3815
  | 3824 => contactCount3824
  | 3831 => contactCount3831
  | 3836 => contactCount3836
  | 3839 => contactCount3839
  | 3968 => contactCount3968
  | 3975 => contactCount3975
  | 3996 => contactCount3996
  | 3999 => contactCount3999
  | 4016 => contactCount4016
  | 4023 => contactCount4023
  | 4028 => contactCount4028
  | 4031 => contactCount4031
  | 4064 => contactCount4064
  | 4071 => contactCount4071
  | 4080 => contactCount4080
  | 4087 => contactCount4087
  | 4092 => contactCount4092
  | 4095 => contactCount4095
  | 6144 => contactCount6144
  | 6151 => contactCount6151
  | 6172 => contactCount6172
  | 6175 => contactCount6175
  | 6192 => contactCount6192
  | 6199 => contactCount6199
  | 6204 => contactCount6204
  | 6207 => contactCount6207
  | 6368 => contactCount6368
  | 6375 => contactCount6375
  | 6384 => contactCount6384
  | 6391 => contactCount6391
  | 6396 => contactCount6396
  | 6399 => contactCount6399
  | 7040 => contactCount7040
  | 7047 => contactCount7047
  | 7068 => contactCount7068
  | 7071 => contactCount7071
  | 7088 => contactCount7088
  | 7095 => contactCount7095
  | 7100 => contactCount7100
  | 7103 => contactCount7103
  | 7136 => contactCount7136
  | 7143 => contactCount7143
  | 7152 => contactCount7152
  | 7159 => contactCount7159
  | 7164 => contactCount7164
  | 7167 => contactCount7167
  | 7680 => contactCount7680
  | 7687 => contactCount7687
  | 7708 => contactCount7708
  | 7711 => contactCount7711
  | 7728 => contactCount7728
  | 7735 => contactCount7735
  | 7740 => contactCount7740
  | 7743 => contactCount7743
  | 7904 => contactCount7904
  | 7911 => contactCount7911
  | 7920 => contactCount7920
  | 7927 => contactCount7927
  | 7932 => contactCount7932
  | 7935 => contactCount7935
  | 8064 => contactCount8064
  | 8071 => contactCount8071
  | 8092 => contactCount8092
  | 8095 => contactCount8095
  | 8112 => contactCount8112
  | 8119 => contactCount8119
  | 8124 => contactCount8124
  | 8127 => contactCount8127
  | 8160 => contactCount8160
  | 8167 => contactCount8167
  | 8176 => contactCount8176
  | 8183 => contactCount8183
  | 8188 => contactCount8188
  | 8191 => contactCount8191
  | 12289 => contactCount12289
  | 12295 => contactCount12295
  | 12317 => contactCount12317
  | 12319 => contactCount12319
  | 12337 => contactCount12337
  | 12343 => contactCount12343
  | 12349 => contactCount12349
  | 12351 => contactCount12351
  | 12513 => contactCount12513
  | 12519 => contactCount12519
  | 12529 => contactCount12529
  | 12535 => contactCount12535
  | 12541 => contactCount12541
  | 12543 => contactCount12543
  | 13185 => contactCount13185
  | 13191 => contactCount13191
  | 13213 => contactCount13213
  | 13215 => contactCount13215
  | 13233 => contactCount13233
  | 13239 => contactCount13239
  | 13245 => contactCount13245
  | 13247 => contactCount13247
  | 13281 => contactCount13281
  | 13287 => contactCount13287
  | 13297 => contactCount13297
  | 13303 => contactCount13303
  | 13309 => contactCount13309
  | 13311 => contactCount13311
  | 14337 => contactCount14337
  | 14343 => contactCount14343
  | 14365 => contactCount14365
  | 14367 => contactCount14367
  | 14385 => contactCount14385
  | 14391 => contactCount14391
  | 14397 => contactCount14397
  | 14399 => contactCount14399
  | 14561 => contactCount14561
  | 14567 => contactCount14567
  | 14577 => contactCount14577
  | 14583 => contactCount14583
  | 14589 => contactCount14589
  | 14591 => contactCount14591
  | 15233 => contactCount15233
  | 15239 => contactCount15239
  | 15261 => contactCount15261
  | 15263 => contactCount15263
  | 15281 => contactCount15281
  | 15287 => contactCount15287
  | 15293 => contactCount15293
  | 15295 => contactCount15295
  | 15329 => contactCount15329
  | 15335 => contactCount15335
  | 15345 => contactCount15345
  | 15351 => contactCount15351
  | 15357 => contactCount15357
  | 15359 => contactCount15359
  | 15873 => contactCount15873
  | 15879 => contactCount15879
  | 15901 => contactCount15901
  | 15903 => contactCount15903
  | 15921 => contactCount15921
  | 15927 => contactCount15927
  | 15933 => contactCount15933
  | 15935 => contactCount15935
  | 16097 => contactCount16097
  | 16103 => contactCount16103
  | 16113 => contactCount16113
  | 16119 => contactCount16119
  | 16125 => contactCount16125
  | 16127 => contactCount16127
  | 16257 => contactCount16257
  | 16263 => contactCount16263
  | 16285 => contactCount16285
  | 16287 => contactCount16287
  | 16305 => contactCount16305
  | 16311 => contactCount16311
  | 16317 => contactCount16317
  | 16319 => contactCount16319
  | 16353 => contactCount16353
  | 16359 => contactCount16359
  | 16369 => contactCount16369
  | 16375 => contactCount16375
  | 16381 => contactCount16381
  | 16383 => contactCount16383
  | m => rimBatch.nameCounts certificateWidth m

theorem cachedContactCounts_eq (m : ℕ) : cachedContactCounts m = rimBatch.nameCounts certificateWidth m := by
  unfold cachedContactCounts
  split
  · exact contactCount0_check.symm
  · exact contactCount7_check.symm
  · exact contactCount28_check.symm
  · exact contactCount31_check.symm
  · exact contactCount48_check.symm
  · exact contactCount55_check.symm
  · exact contactCount60_check.symm
  · exact contactCount63_check.symm
  · exact contactCount224_check.symm
  · exact contactCount231_check.symm
  · exact contactCount240_check.symm
  · exact contactCount247_check.symm
  · exact contactCount252_check.symm
  · exact contactCount255_check.symm
  · exact contactCount896_check.symm
  · exact contactCount903_check.symm
  · exact contactCount924_check.symm
  · exact contactCount927_check.symm
  · exact contactCount944_check.symm
  · exact contactCount951_check.symm
  · exact contactCount956_check.symm
  · exact contactCount959_check.symm
  · exact contactCount992_check.symm
  · exact contactCount999_check.symm
  · exact contactCount1008_check.symm
  · exact contactCount1015_check.symm
  · exact contactCount1020_check.symm
  · exact contactCount1023_check.symm
  · exact contactCount3584_check.symm
  · exact contactCount3591_check.symm
  · exact contactCount3612_check.symm
  · exact contactCount3615_check.symm
  · exact contactCount3632_check.symm
  · exact contactCount3639_check.symm
  · exact contactCount3644_check.symm
  · exact contactCount3647_check.symm
  · exact contactCount3808_check.symm
  · exact contactCount3815_check.symm
  · exact contactCount3824_check.symm
  · exact contactCount3831_check.symm
  · exact contactCount3836_check.symm
  · exact contactCount3839_check.symm
  · exact contactCount3968_check.symm
  · exact contactCount3975_check.symm
  · exact contactCount3996_check.symm
  · exact contactCount3999_check.symm
  · exact contactCount4016_check.symm
  · exact contactCount4023_check.symm
  · exact contactCount4028_check.symm
  · exact contactCount4031_check.symm
  · exact contactCount4064_check.symm
  · exact contactCount4071_check.symm
  · exact contactCount4080_check.symm
  · exact contactCount4087_check.symm
  · exact contactCount4092_check.symm
  · exact contactCount4095_check.symm
  · exact contactCount6144_check.symm
  · exact contactCount6151_check.symm
  · exact contactCount6172_check.symm
  · exact contactCount6175_check.symm
  · exact contactCount6192_check.symm
  · exact contactCount6199_check.symm
  · exact contactCount6204_check.symm
  · exact contactCount6207_check.symm
  · exact contactCount6368_check.symm
  · exact contactCount6375_check.symm
  · exact contactCount6384_check.symm
  · exact contactCount6391_check.symm
  · exact contactCount6396_check.symm
  · exact contactCount6399_check.symm
  · exact contactCount7040_check.symm
  · exact contactCount7047_check.symm
  · exact contactCount7068_check.symm
  · exact contactCount7071_check.symm
  · exact contactCount7088_check.symm
  · exact contactCount7095_check.symm
  · exact contactCount7100_check.symm
  · exact contactCount7103_check.symm
  · exact contactCount7136_check.symm
  · exact contactCount7143_check.symm
  · exact contactCount7152_check.symm
  · exact contactCount7159_check.symm
  · exact contactCount7164_check.symm
  · exact contactCount7167_check.symm
  · exact contactCount7680_check.symm
  · exact contactCount7687_check.symm
  · exact contactCount7708_check.symm
  · exact contactCount7711_check.symm
  · exact contactCount7728_check.symm
  · exact contactCount7735_check.symm
  · exact contactCount7740_check.symm
  · exact contactCount7743_check.symm
  · exact contactCount7904_check.symm
  · exact contactCount7911_check.symm
  · exact contactCount7920_check.symm
  · exact contactCount7927_check.symm
  · exact contactCount7932_check.symm
  · exact contactCount7935_check.symm
  · exact contactCount8064_check.symm
  · exact contactCount8071_check.symm
  · exact contactCount8092_check.symm
  · exact contactCount8095_check.symm
  · exact contactCount8112_check.symm
  · exact contactCount8119_check.symm
  · exact contactCount8124_check.symm
  · exact contactCount8127_check.symm
  · exact contactCount8160_check.symm
  · exact contactCount8167_check.symm
  · exact contactCount8176_check.symm
  · exact contactCount8183_check.symm
  · exact contactCount8188_check.symm
  · exact contactCount8191_check.symm
  · exact contactCount12289_check.symm
  · exact contactCount12295_check.symm
  · exact contactCount12317_check.symm
  · exact contactCount12319_check.symm
  · exact contactCount12337_check.symm
  · exact contactCount12343_check.symm
  · exact contactCount12349_check.symm
  · exact contactCount12351_check.symm
  · exact contactCount12513_check.symm
  · exact contactCount12519_check.symm
  · exact contactCount12529_check.symm
  · exact contactCount12535_check.symm
  · exact contactCount12541_check.symm
  · exact contactCount12543_check.symm
  · exact contactCount13185_check.symm
  · exact contactCount13191_check.symm
  · exact contactCount13213_check.symm
  · exact contactCount13215_check.symm
  · exact contactCount13233_check.symm
  · exact contactCount13239_check.symm
  · exact contactCount13245_check.symm
  · exact contactCount13247_check.symm
  · exact contactCount13281_check.symm
  · exact contactCount13287_check.symm
  · exact contactCount13297_check.symm
  · exact contactCount13303_check.symm
  · exact contactCount13309_check.symm
  · exact contactCount13311_check.symm
  · exact contactCount14337_check.symm
  · exact contactCount14343_check.symm
  · exact contactCount14365_check.symm
  · exact contactCount14367_check.symm
  · exact contactCount14385_check.symm
  · exact contactCount14391_check.symm
  · exact contactCount14397_check.symm
  · exact contactCount14399_check.symm
  · exact contactCount14561_check.symm
  · exact contactCount14567_check.symm
  · exact contactCount14577_check.symm
  · exact contactCount14583_check.symm
  · exact contactCount14589_check.symm
  · exact contactCount14591_check.symm
  · exact contactCount15233_check.symm
  · exact contactCount15239_check.symm
  · exact contactCount15261_check.symm
  · exact contactCount15263_check.symm
  · exact contactCount15281_check.symm
  · exact contactCount15287_check.symm
  · exact contactCount15293_check.symm
  · exact contactCount15295_check.symm
  · exact contactCount15329_check.symm
  · exact contactCount15335_check.symm
  · exact contactCount15345_check.symm
  · exact contactCount15351_check.symm
  · exact contactCount15357_check.symm
  · exact contactCount15359_check.symm
  · exact contactCount15873_check.symm
  · exact contactCount15879_check.symm
  · exact contactCount15901_check.symm
  · exact contactCount15903_check.symm
  · exact contactCount15921_check.symm
  · exact contactCount15927_check.symm
  · exact contactCount15933_check.symm
  · exact contactCount15935_check.symm
  · exact contactCount16097_check.symm
  · exact contactCount16103_check.symm
  · exact contactCount16113_check.symm
  · exact contactCount16119_check.symm
  · exact contactCount16125_check.symm
  · exact contactCount16127_check.symm
  · exact contactCount16257_check.symm
  · exact contactCount16263_check.symm
  · exact contactCount16285_check.symm
  · exact contactCount16287_check.symm
  · exact contactCount16305_check.symm
  · exact contactCount16311_check.symm
  · exact contactCount16317_check.symm
  · exact contactCount16319_check.symm
  · exact contactCount16353_check.symm
  · exact contactCount16359_check.symm
  · exact contactCount16369_check.symm
  · exact contactCount16375_check.symm
  · exact contactCount16381_check.symm
  · exact contactCount16383_check.symm
  · rfl

end FiveMinus.Certificate
