// Lower Riemann sums for 24-by-24 step densities under the quadratic clock.
// Each output row is one pivot and contains 576 nonnegative integer numerators.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Int = std::int64_t;
constexpr int cells = 24;
constexpr Int unit = 1 << 18;  // ticks per cell in the dominant coordinate
constexpr int slices = 7680;   // slope subinterval width 1/slices

Int floor_div(Int n, Int d) {
    return n / d - (n % d < 0);
}

Int ceil_div(Int n, Int d) {
    return -floor_div(-n, d);
}

void constrain_transverse(int slope, int low, int high, Int& left, Int& right) {
    if (slope < 0) {
        constrain_transverse(-slope, -high, -low, left, right);
    } else if (slope > 0) {
        left = std::max(left, ceil_div(Int(low) * unit * slices, slope));
        right = std::min(right, floor_div(Int(high) * unit * slices, slope));
    } else if (low > 0 || high < 0) {
        right = left;
    }
}

void add_chart(int px, int py, bool transposed, const std::vector<int>& test,
               std::array<Int, cells*cells>& total) {
    const int bins = static_cast<int>(test.size());
    for (int a = -slices; a < slices; ++a) {
        const int b = a + 1;
        const Int g = test[(a + slices) / (2*slices / bins)];
        if (g == 0) continue;

        // Enclose the nonzero earlier-time root on this entire slope interval.
        const Int dmin = slices*slices + std::min(a*a, b*b);
        const Int dmax = slices*slices + std::max(a*a, b*b);
        const Int nl = 2*unit*slices * ((cells-px)*slices + a*(cells-py));
        const Int nh = 2*unit*slices * ((cells-px)*slices + b*(cells-py));
        const Int left_end = std::min<Int>(0, floor_div(nl, nl >= 0 ? dmax : dmin));
        const Int right_start = std::max<Int>(0, ceil_div(nh, nh >= 0 ? dmin : dmax));

        for (int i = 0; i < cells; ++i) {
            const int x = i - px;
            const auto corners = std::array<int,4>{a*x, a*(x+1), b*x, b*(x+1)};
            const auto range = std::minmax_element(corners.begin(), corners.end());
            const int first = std::max<Int>(0, py + floor_div(*range.first, slices));
            const int stop = std::min<Int>(cells, py + ceil_div(*range.second, slices));
            for (int j = first; j < stop; ++j) {
                Int lo = x*unit, hi = (x+1)*unit;
                constrain_transverse(a, j-py, j+1-py, lo, hi);
                constrain_transverse(b, j-py, j+1-py, lo, hi);
                const Int before = std::max<Int>(0, std::min(hi, left_end) - lo);
                const Int after = std::max<Int>(0, hi - std::max(lo, right_start));
                const int cell = transposed ? j*cells+i : i*cells+j;
                total[cell] += g * (before + after);
            }
        }
    }
}

int main() {
    int count, bins;
    if (!(std::cin >> count >> bins) || count < 1 || count > 625 ||
        bins < 1 || bins > 240 || (2*slices) % bins != 0) return 1;
    for (int p = 0; p < count; ++p) {
        int px, py;
        if (!(std::cin >> px >> py) || px < 0 || px > cells ||
            py < 0 || py > cells) return 1;
        std::array<Int,cells*cells> total{};
        for (int chart = 0; chart < 2; ++chart) {
            std::vector<int> test(bins);
            for (int& v : test) {
                if (!(std::cin >> v) || v < 0 || v > 10000) return 1;
            }
            add_chart(chart ? py : px, chart ? px : py, chart != 0, test, total);
        }
        for (Int v : total) std::cout << v << ' ';
        std::cout << '\n';
    }
    std::cin >> std::ws;
    return std::cin.eof() ? 0 : 1;
}
