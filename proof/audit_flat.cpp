// Standalone exact check at 5. Read a whitespace stream from export_flat.py.
// Only a C++20 compiler with 128-bit integer support is needed.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
#ifdef NDEBUG
#error assertions required
#endif
using namespace std;
using Wide = __int128_t;
using Word = array<int, 14>;
using Blocks = array<unsigned, 10>;
struct Term {
  long long w;
  vector<int> star;
  vector<array<int, 3>> chords;
};
long long read_between(long long lo, long long hi) {
  long long x;
  if (!(cin >> x) || x < lo || x > hi)
    abort();
  return x;
}
// An extra point joining an earlier block makes just one new arc,
// from that block's last occurrence. Test it against every earlier pair.
vector<Word> words;
void generate_words(Word p, int n, int names) {
  if (n == 14) {
    if (p.back() != p.front())
      words.push_back(p);
    return;
  }
  for (int a = 0; a <= names; a++) {
    if (n && p[n - 1] == a)
      continue;
    bool ok = true;
    if (a < names) {
      int h = n - 1;
      while (p[h] != a)
        --h;
      for (int i = 0; i < h; i++)
        for (int j = h + 1; j < n; j++)
          if (p[i] == p[j])
            ok = false;
    }
    if (ok) {
      p[n] = a;
      generate_words(p, n + 1, max(names, a + 1));
    }
  }
}
Word relabel(Word p, int offset, int dir) {
  Word q, names;
  names.fill(-1);
  int t = 0;
  for (int i = 0; i < 14; i++) {
    int &j = names[p[(offset + 14 + dir * i) % 14]];
    if (j == -1)
      j = t++;
    q[i] = j;
  }
  return q;
}
// Vertices 0..7 are cyclic, 8 and 9 are the two adjacent centres.
// Expand the 19 internal inequalities by literal edge subsets.
map<Blocks, int> expansion() {
  vector<pair<int, int>> edges = {{8, 9}};
  Blocks rim{};
  int first = 0;
  for (int i = 0; i < 8; i++) {
    edges.emplace_back(i, (i + 1) % 8);
    if (i >= 2 && i <= 6)
      edges.emplace_back(i, 8);
    if (i <= 2 || i >= 6)
      edges.emplace_back(i, 9);
    int advance = (i == 2 || i == 6) ? 1 : 2;
    for (int j = 0; j <= advance; j++)
      rim[i] |= 1u << ((first + j) % 14);
    first += advance;
  }
  assert(first == 14 && edges.size() == 19);
  map<Blocks, int> coeff;
  for (unsigned s = 0; s < (1u << 19); s++) {
    Blocks id;
    iota(id.begin(), id.end(), 0u);
    for (unsigned t = s; t; t &= t - 1) {
      auto [u, v] = edges[countr_zero(t)];
      auto a = id[u], b = id[v];
      for (auto &x : id)
        if (x == a)
          x = b;
    }
    Blocks row{};
    for (int j = 0; j < 10; j++)
      row[id[j]] |= rim[j] | (1u << 14);
    sort(row.rbegin(), row.rend());
    coeff[row] += popcount(s) % 2 ? -1 : 1;
  }
  return coeff;
}
int main() {
  const long long scale = read_between(100000000000, 100000000000);
  vector<Term> A(25399);
  Wide mass = 0;
  for (auto &t : A) {
    t.w = read_between(0, 37000 * scale);
    mass += t.w;
    int s = read_between(0, 14), m = read_between(0, 14 - s);
    while (s--)
      t.star.push_back(read_between(0, 13));
    while (m--) {
      int i = read_between(0, 13), j = read_between(0, 13),
          b = read_between(0, 1);
      assert(i != j);
      if (i > j)
        swap(i, j);
      t.chords.push_back({i, j, b});
    }
    for (auto [i, j, b] : t.chords) {
      for (auto [u, v, c] : t.chords)
        assert(!(i < u && u < j && j < v));
      // Find the face for the star by cutting the polygon along
      // each chord. All spokes must lie on a single side.
      for (int a : t.star)
        for (int c : t.star)
          assert(!(i < a && a < j && (c < i || c > j)));
    }
  }
  string extra;
  assert(!(cin >> extra) && cin.eof() && mass < 37000 * scale);
  generate_words({}, 0, 0);
  assert(words.size() == 30537);
  auto rank = [](const Word &p) { return *max_element(p.begin(), p.end()); };
  sort(words.begin(), words.end(),
       [&](auto &p, auto &q) { return rank(p) > rank(q); });
  auto parts = expansion();
  map<Word, long long> test;
  vector<Wide> value;
  for (auto &p : words) {
    // Each block contributes five minus the number of named
    // colours it touches. Cache those factors for this word.
    array<unsigned, 1 << 14> names{};
    array<int, 1 << 14> factor{};
    factor[0] = 5;
    for (unsigned j = 1; j < names.size(); j++) {
      names[j] = names[j & (j - 1)] | (1u << p[countr_zero(j)]);
      factor[j] = 5 - popcount(names[j]);
    }
    long long total = 0;
    for (auto &[row, coeff] : parts) {
      long long term = coeff;
      for (auto b : row) {
        if (!b || !term)
          break;
        term *= factor[b & 16383];
      }
      total += term;
    }
    // Absolute sum <= 2^19 * 9^10 for the preceding loop.
    value.push_back(Wide(4) * scale * total);
    long long v = 0;
    for (auto &t : A) {
      bool ok = true;
      for (auto [i, j, b] : t.chords)
        if ((p[i] == p[j]) != b) {
          ok = false;
          break;
        }
      if (ok) {
        unsigned mask = 0;
        for (int i : t.star)
          mask |= 1u << p[i];
        v += t.w * (mask ? 5 - popcount(mask) : 1);
      }
    }
    assert(test.emplace(p, v).second);
  }
  for (size_t i = 0; i < words.size(); i++) {
    auto &p = words[i];
    for (int j : {0, 7})
      value[i] -= test.at(relabel(p, j, 1));
    for (int j : {2, 9})
      value[i] -= test.at(relabel(p, j, -1));
  }
  // Subtract each equality coefficient from ALL stricter equality
  // assignments. The numerical checks before each update also bound
  // all intermediate absolute values by 30537 * 2^90 plus the input.
  Wide lower = 0;
  for (size_t i = 0; i < words.size(); i++) {
    auto &p = words[i];
    assert(value[i] > -(Wide(1) << 90) && value[i] < (Wide(1) << 90));
    if (!i || value[i] < 0)
      lower += value[i];
    if (!value[i])
      continue;
    vector<pair<int, int>> eq;
    for (int j = 1; j < 14; j++)
      for (int k = 0; k < j; k++)
        if (p[j] == p[k]) {
          eq.emplace_back(j, k);
          break;
        }
    for (size_t h = i + 1; h < words.size(); h++) {
      auto &q = words[h];
      bool match = true;
      for (auto [j, k] : eq)
        if (q[j] != q[k]) {
          match = false;
          break;
        }
      if (match)
        value[h] -= value[i];
    }
  }
  assert(value.front() == 4000000004LL && lower == 3999961748LL);
  cout << words.size() << " words, reserve " << (long long)lower << "/"
       << 4 * scale << "\n";
}
