// Verify a sum of integer flag squares on every graph with eight vertices.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Int = std::int64_t;
using Wide = __int128_t;
using Vertices = std::array<int, 8>;
constexpr int factorial[] = {1, 1, 2, 6, 24, 120, 720, 5040, 40320};

void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

int read_int() {
    int value;
    require(bool(std::cin >> value), "incomplete input");
    return value;
}

int edge_index(int a, int b) {
    if (a > b) std::swap(a,b);
    return b*(b-1)/2 + a;
}

int edge(int graph, int a, int b) {
    return (graph >> edge_index(a,b)) & 1;
}

int induced(int graph, const Vertices& order, int size) {
    int result = 0;
    for (int j=1; j<size; ++j)
        for (int i=0; i<j; ++i)
            result |= edge(graph, order[i], order[j]) << edge_index(i,j);
    return result;
}

struct Canonical {
    int mask = 1 << 28;
    int orders = 0;
};

// Enumerate every ordering of nondecreasing degree. The number attaining
// the least mask equals the size of the graph's automorphism group.
void canonicalize(int graph, const Vertices& degree, Vertices& order, int used,
                  int depth, Canonical& result) {
    if (depth == 8) {
        int mask = induced(graph, order, 8);
        if (mask < result.mask) result = {mask, 1};
        else if (mask == result.mask) ++result.orders;
        return;
    }
    int minimum = 8;
    for (int i=0; i<8; ++i) if (!(used & (1<<i))) minimum=std::min(minimum,degree[i]);
    for (int i=0; i<8; ++i) if (!(used & (1<<i)) && degree[i]==minimum) {
        order[depth]=i;
        canonicalize(graph,degree,order,used | (1<<i),depth+1,result);
    }
}

struct Block {
    int roots, type, flags;
    std::vector<Int> gram;
};

struct RootOrdering {
    int block;
    std::array<int,64> attachments{};
};

struct Family {
    std::vector<std::vector<RootOrdering>> orderings;
    std::vector<int> flag;
};

struct Scheme {
    int root_count, other_count;
    Vertices root{}, other{};
    std::vector<std::pair<int,int>> splits;
};

std::vector<Scheme> make_schemes() {
    std::vector<Scheme> schemes;
    for (int mask=0; mask<256; ++mask) {
        int k = __builtin_popcount(unsigned(mask));
        if (k>6 || k%2!=0) continue;
        Scheme s{};
        for (int i=0; i<8; ++i) {
            if (mask & (1<<i)) s.root[s.root_count++]=i;
            else s.other[s.other_count++]=i;
        }
        const int full = (1<<s.other_count)-1;
        // Swapping two equally sized tails gives the same Gram entry.
        for (int left=1; left<full; left+=2)
            if (__builtin_popcount(unsigned(left)) == s.other_count/2)
                s.splits.emplace_back(left,full^left);
        schemes.push_back(s);
    }
    return schemes;
}

int flag_mask(int graph, const Scheme& s, int selected, const Vertices& attachment,
              int root_type) {
    int result=root_type, length=0;
    Vertices tail{};
    for (int j=0; j<s.other_count; ++j) if (selected & (1<<j)) {
        const int vertex = s.root_count+length, shift=vertex*(vertex-1)/2;
        result |= attachment[j] << shift;
        for (int i=0; i<length; ++i)
            result |= edge(graph,s.other[j],tail[i]) << (shift+s.root_count+i);
        tail[length++]=s.other[j];
    }
    return result;
}

std::vector<Block> read_blocks(std::array<Family,7>& families) {
    for (int k : {0,2,4,6}) {
        int order=(8+k)/2;
        families[k].orderings.resize(1<<(k*(k-1)/2));
        families[k].flag.assign(1<<(order*(order-1)/2),-1);
    }
    int count=read_int();
    require(count==170,"wrong number of blocks");
    std::vector<Block> blocks;
    for (int t=0; t<count; ++t) {
        int k=read_int(), type=read_int(), flags=read_int(), rank=read_int();
        require(k>=0 && k<=6 && !(k%2) && type>=0 && type<(1<<(k*(k-1)/2)),
                "invalid root type");
        require(flags>=1 && flags<=272 && rank>=1 && rank<=272,"invalid block size");
        auto& family=families[k];
        Vertices order{0,1,2,3,4,5,6,7};
        do {
            int original=induced(type,order,k);
            RootOrdering root{t,{}};
            for (int mask=0; mask<(1<<k); ++mask)
                for (int i=0; i<k; ++i) root.attachments[mask] |= ((mask>>i)&1)<<order[i];
            family.orderings[original].push_back(root);
        } while (std::next_permutation(order.begin(),order.begin()+k));
        const int size=(8+k)/2, root_bits=(1<<(k*(k-1)/2))-1;
        for (int f=0; f<flags; ++f) {
            int flag=read_int();
            require(flag>=0 && flag<int(family.flag.size()) && (flag & root_bits)==type,
                    "flag has wrong root");
            do {
                int& dest=family.flag[induced(flag,order,size)];
                require(dest==-1 || dest==f,"overlapping flag orbits");
                dest=f;
            } while (std::next_permutation(order.begin()+k,order.begin()+size));
        }
        std::vector<int> vectors(flags*rank);
        for (int& v : vectors) {
            v=read_int();
            require(v>=-200000000 && v<=200000000,"flag vector out of range");
        }
        Block block{k,type,flags,std::vector<Int>(flags*flags)};
        for (int i=0; i<flags; ++i) for (int j=0; j<=i; ++j) {
            Wide dot=0;
            for (int r=0; r<rank; ++r) dot+=Int(vectors[i*rank+r])*vectors[j*rank+r];
            require(dot>=std::numeric_limits<Int>::min() && dot<=std::numeric_limits<Int>::max(),
                    "Gram entry overflow");
            block.gram[i*flags+j]=block.gram[j*flags+i]=Int(dot);
        }
        blocks.push_back(std::move(block));
    }
    return blocks;
}

Wide flag_numerator(int graph, const std::vector<Scheme>& schemes,
                    const std::array<Family,7>& families, const std::vector<Block>& blocks) {
    Wide sum=0;
    for (const Scheme& s : schemes) {
        const int k=s.root_count, tail=s.other_count/2;
        const Family& f=families[k];
        int root_mask=induced(graph,s.root,k);
        Vertices original{};
        for (int j=0; j<s.other_count; ++j)
            for (int i=0; i<k; ++i) original[j] |= edge(graph,s.root[i],s.other[j])<<i;
        for (const auto& root : f.orderings[root_mask]) {
            const Block& block=blocks[root.block];
            Vertices attachment{};
            for (int j=0; j<s.other_count; ++j) attachment[j]=root.attachments[original[j]];
            for (auto [left,right] : s.splits) {
                int i=f.flag[flag_mask(graph,s,left,attachment,block.type)];
                int j=f.flag[flag_mask(graph,s,right,attachment,block.type)];
                if (i>=0 && j>=0)
                    sum+=Wide(2*factorial[tail]*factorial[tail])*block.gram[i*block.flags+j];
            }
        }
    }
    return sum;
}

int main() {
    try {
        std::array<Family,7> families;
        const auto blocks=read_blocks(families);
        const auto schemes=make_schemes();
        const int n=read_int();
        require(n==12346,"wrong number of hosts");
        std::set<int> canonical;
        Int labelled=0;
        constexpr Int den=40320LL*100000000000000LL;
        constexpr Int bound=19779979LL*(den/100000000000LL);
        Wide minimum=Wide(den)*100;
        for (int h=0; h<n; ++h) {
            int graph=read_int();
            require(graph>=0 && graph<(1<<28),"invalid graph");
            Vertices degree{}, order{};
            for (int j=1; j<8; ++j) for (int i=0; i<j; ++i) {
                degree[i]+=edge(graph,i,j);
                degree[j]+=edge(graph,i,j);
            }
            Canonical rep;
            canonicalize(graph,degree,order,0,0,rep);
            require(canonical.insert(rep.mask).second && 40320%rep.orders==0,"host orbit error");
            labelled+=40320/rep.orders;
            int red5=0, blue7=0;
            for (int set=0; set<256; ++set) {
                int size=__builtin_popcount(unsigned(set));
                if (size!=5 && size!=7) continue;
                int j=0;
                for (int i=0; i<8; ++i) if (set & (1<<i)) order[j++]=i;
                int sub=induced(graph,order,size);
                red5+=(size==5 && sub==0);
                blue7+=(size==7 && sub==(1<<21)-1);
            }
            Wide lhs=Wide(red5)*(den/56)+Wide(blue7)*982563*(den/80000);
            Wide slack=lhs-flag_numerator(graph,schemes,families,blocks)-bound;
            require(slack>=0,"negative host inequality");
            minimum=std::min(minimum,slack);
        }
        std::cin >> std::ws;
        require(std::cin.eof() && labelled==(1<<28),"incomplete coverage");
        std::cout << n << " isomorphism classes, " << labelled << " labelled graphs.\n"
                  << "All inequalities pass. Minimum excess " << Int(minimum) << "/" << den << ".\n";
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
