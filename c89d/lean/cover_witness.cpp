// Candidate isomorphisms for extending each small graph by one vertex.
// The Lean development checks the representatives and every proposed
// relabelling.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <vector>

using Order = std::array<unsigned, 8>;
using Word = std::uint32_t;

unsigned tri(unsigned n) { return n * (n - 1) / 2; }
unsigned edge(Word g, unsigned i, unsigned j) {
  if (i > j)
    std::swap(i, j);
  return (g >> (tri(j) + i)) & 1;
}
Word induced(Word g, const Order &p, unsigned n) {
  Word h = 0;
  for (unsigned j = 1; j < n; ++j)
    for (unsigned i = 0; i < j; ++i)
      h |= edge(g, p[i], p[j]) << (tri(j) + i);
  return h;
}
struct Canon {
  Word mask;
  Order order;
};
Canon canonical(Word g, unsigned n) {
  Order deg{}, p{}, best{};
  std::iota(p.begin(), p.end(), 0);
  for (unsigned j = 1; j < n; ++j)
    for (unsigned i = 0; i < j; ++i)
      if (edge(g, i, j)) {
        ++deg[i];
        ++deg[j];
      }
  std::stable_sort(p.begin(), p.begin() + n,
                   [&](auto i, auto j) { return deg[i] < deg[j]; });
  Word minimum = Word(1) << tri(n);
  auto visit = [&](auto &&self, unsigned start) -> void {
    if (start == n) {
      Word mask = induced(g, p, n);
      if (mask < minimum) {
        minimum = mask;
        best = p;
      }
      return;
    }
    unsigned end = start + 1;
    while (end < n && deg[p[end]] == deg[p[start]])
      ++end;
    do {
      self(self, end);
    } while (std::next_permutation(p.begin() + start, p.begin() + end));
  };
  visit(visit, 0);
  return {minimum, best};
}
int main(int argc, char **argv) {
  if (argc != 2)
    throw std::runtime_error("expected the list of final representatives");
  std::ifstream in(argv[1]);
  unsigned count;
  in >> count;
  if (count != 12346)
    throw std::runtime_error("wrong host count");
  std::vector<Word> last(count);
  for (auto &x : last)
    if (!(in >> x))
      throw std::runtime_error("truncated input");
  std::vector<Word> prev{0};
  std::cout << "0\n";
  for (unsigned n = 0; n < 8; ++n) {
    std::vector<Word> next;
    std::vector<std::uint64_t> witness;
    std::map<Word, std::pair<unsigned, Order>> where;
    if (n == 7) {
      next = last;
      for (unsigned i = 0; i < next.size(); ++i) {
        auto c = canonical(next[i], 8);
        if (!where.emplace(c.mask, std::make_pair(i, c.order)).second)
          throw std::runtime_error("duplicate final class");
      }
    }
    for (auto smaller : prev)
      for (Word neighbours = 0; neighbours < (Word(1) << n); ++neighbours) {
        Word expanded = smaller | (neighbours << tri(n));
        auto c = canonical(expanded, n + 1);
        auto it = where.find(c.mask);
        if (it == where.end()) {
          if (n == 7)
            throw std::runtime_error("missing final class");
          Order id{};
          std::iota(id.begin(), id.end(), 0);
          it = where.emplace(c.mask, std::make_pair(next.size(), id)).first;
          next.push_back(c.mask);
        }
        auto [index, target] = it->second;
        std::uint64_t perm = 0;
        for (unsigned j = 0; j <= n; ++j)
          perm |= std::uint64_t(target[j]) << (3 * c.order[j]);
        witness.push_back((std::uint64_t(index) << 24) | perm);
      }
    for (unsigned i = 0; i < next.size(); ++i)
      std::cout << (i ? " " : "") << next[i];
    std::cout << '\n';
    for (unsigned i = 0; i < witness.size(); ++i)
      std::cout << (i ? " " : "") << witness[i];
    std::cout << '\n';
    prev = std::move(next);
  }
}
