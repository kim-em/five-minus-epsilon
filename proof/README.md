# The 5−ε colour theorem

Read [interval.pdf](interval.pdf) for the paper. The source is
[interval.tex](interval.tex). The only computer-assisted step is the
flat certificate in Appendix A. Run from this directory with
Python 3 and a C++20 compiler supporting 128-bit integers.

```sh
g++ -std=c++20 -O3 audit_flat.cpp -o audit_flat
python3 export_flat.py | ./audit_flat
```

The expected output is `30537 words, reserve 3999961748/400000000000`.
The executable refuses builds with assertions disabled. The exporter
decodes the included gzip-compressed JSON. No package installation,
network access or optimisation solver is needed.

Run `bash build.sh` to typeset the paper twice with pdfLaTeX and check
the orientation of every page with Poppler’s `pdfinfo`. The build stops on
overfull boxes or unresolved references before replacing the PDF. With TeX Live
alone, run `pdflatex interval.tex` twice.

The companion Lean archive includes its own proof of the certificate.
The independent C++ calculation above checks the numerical identity only.

The SHA-256 digest of `flat-d2834.json.gz` is
`007fe0c1efe9c2afd55d0c5d445b42a7f426d683e8ac3314fa4a8d42240ee337`.

## Maintaining Appendix B

[results.txt](results.txt) pairs each result's LaTeX label with a short title
and the Lean declarations under `FiveMinus`. The PDF uses LaTeX references, so
inserting a lemma updates subsequent numbers automatically. Put the label
immediately after the start of each result or equation, after any optional
title. Place a label immediately after an explicit equation tag.

Run these commands with the paper and Lean directories side by side.

    python3 sync_results.py --write
    bash build.sh
    python3 sync_results.py --lean

The first command updates [results.tex](results.tex), the index in
`lean/PROOF.md` and the checks in `lean/Audit.lean`. The paper build rejects
missing labels, unmatched entries and stale generated files. The last
command runs the Lean audit, including every declaration in the table.
Review the correspondence whenever a statement changes. A name check
alone cannot determine whether the theorem still expresses the same claim.

In the paper-only archive, `bash build.sh` checks the labels and generated
table. The Lean archive carries the matching checks in `Audit.lean`.

## Licensing

The paper, including its PDF and LaTeX source, is available under
[CC BY 4.0](CC-BY-4.0.txt). The code and certificate data are available
under [Apache-2.0](Apache-2.0.txt). The ten-vertex configuration comes
from [Inoue and coauthors’ catalogue](https://github.com/near-linear-4ct/reducible-configurations/blob/main/D/D2834.conf).
Its [MIT notice](catalogue-LICENSE.txt) is included.
