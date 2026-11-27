// All packing nine-colorings of C4 times a cycle, using finite-interval pruning.
// Compile with g++ -O3 -std=c++17 nine_windows.cpp -o nine_windows .
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using Column = std::uint16_t;
using Window = std::array<Column,9>;
using Overlap = std::array<Column,8>;
using Position = std::array<int,4>;

// A color is recorded as its actual label in four row nibbles.
int at(Column col,int row) { return (col >> (4*row)) & 15; }
int row_distance(int a,int b) { return std::min(std::abs(a-b),4-std::abs(a-b)); }
struct OverlapHash {
    std::size_t operator()(const Overlap& key) const {
        std::uint64_t h=0x517cc1b727220a95ULL;
        for (auto col:key) h=(h^col)*0x100000001b3ULL;
        return h;
    }
};

// For each color and row, earliest column in which using that color in that row
// is permitted by all previously placed vertices. This also handles the current
// column rows that have already been assigned. Distinct array snapshots on the
// call stack allow exact backtracking.
using Earliest = std::array<Position,10>;
std::array<std::uint64_t,10> counts{};
std::vector<Window> windows;
void enumerate(Window& word,Earliest& next,int col,int row) {
    if (row==4) {
        counts[col+1]++;
        if (col==8) windows.push_back(word);
        else enumerate(word,next,col+1,0);
        return;
    }
    for (int color=1;color<=9;color++) {
        if (next[color][row]>col) continue;
        const auto saved=next[color];
        for (int s=0;s<4;s++)
            next[color][s]=std::max(next[color][s],col+color+1-row_distance(row,s));
        const int shift=4*row;
        word[col]=static_cast<Column>((word[col]&~(15<<shift)) | (color<<shift));
        enumerate(word,next,col,row+1);
        next[color]=saved;
    }
}
// 0 represents no 9, 1..4 the row of the 9. A nine-column join can fail only
// for label 9 in the same row at horizontal distance 9. All other constraints
// lie in one of the two overlapping windows.
int nine_position(Column col) {
    for(int s=0;s<4;s++) if (at(col,s)==9) return s+1;
    return 0;
}
Overlap prefix(const Window& w) { Overlap key; std::copy_n(w.begin(),8,key.begin()); return key; }
Overlap suffix(const Window& w) { Overlap key; std::copy_n(w.begin()+1,8,key.begin()); return key; }
struct Endpoints {int incoming=0,outgoing=0;};
bool has_extension(int choices,int position) {
    return (choices & (position ? ~(1<<position) : ~0))!=0;
}
bool full_checkerboard(const Window& w) {
    for (auto c:w) {
        int n=0;
        for(int r=0;r<4;r++) n+=at(c,r)==1;
        if(n!=2)return false;
    }
    return true;
}
// The final graph is small enough to compare every ordered pair directly.
// Bounded walk counts are also an independent count of all labeled colorings.
void analyze_core() {
    const int n=static_cast<int>(windows.size());
    std::vector<std::vector<int>> adj(n),rev(n);
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) {
        if(suffix(windows[i])!=prefix(windows[j]))continue;
        const int lead=nine_position(windows[i].front());
        const int tail=nine_position(windows[j].back());
        if(lead && lead==tail) continue;
        adj[i].push_back(j);
        rev[j].push_back(i);
    }
    auto visit=[&](int root,const std::vector<std::vector<int>>& graph) {
        std::vector<int> seq{root},level(n,-1);level[root]=0;
        for(std::size_t i=0;i<seq.size();i++)for(auto y:graph[seq[i]])
            if(level[y]==-1){level[y]=level[seq[i]]+1;seq.push_back(y);}
        return level;
    };
    std::vector<bool> classified(n);
    std::map<std::array<int,5>,int> summary;
    for(int u=0;u<n;u++)if(!classified[u]){
        const auto forward=visit(u,adj),reverse=visit(u,rev);
        std::vector<int> group,loc(n,-1);
        for(int v=0;v<n;v++)if(forward[v]>=0 && reverse[v]>=0){
            loc[v]=static_cast<int>(group.size());group.push_back(v);classified[v]=true;
        }
        const int size=static_cast<int>(group.size());int edges=0,period=0,trace=0;
        for(int v:group)for(int w:adj[v])if(loc[w]>=0){
            edges++;period=std::gcd(period,1+forward[v]-forward[w]);
        }
        if(period!=16)throw std::runtime_error("Unexpected cyclic period.");
        using Matrix=std::vector<std::vector<int>>;
        Matrix T(size,std::vector<int>(size));
        for(int i=0;i<size;i++){
            std::vector<int> paths(size);paths[i]=1;
            for(int step=0;step<16;step++){
                std::vector<int> next(size);
                for(int v:group)for(int w:adj[v])if(loc[w]>=0)next[loc[w]]+=paths[loc[v]];
                paths.swap(next);
            }
            T[i]=paths;trace+=T[i][i];
        }
        int factor=size==16?1:4;
        for(int i=0;i<size;i++)for(int j=0;j<size;j++){
            int two=0;for(int k=0;k<size;k++)two+=T[i][k]*T[k][j];
            if(two!=factor*T[i][j])throw std::runtime_error("Unexpected walk identity.");
        }
        summary[{size,edges,period,trace,factor}]++;
    }
    for(auto item:summary){
        std::cout<<"Components "<<item.second<<", size/arcs/period/trace(M^16)/factor:";
        for(int v:item.first)std::cout<<' '<<v;std::cout<<std::endl;
    }
}
int main() {
    Window word{}; Earliest next{};
    enumerate(word,next,0,0);
    std::cout<<"Legal column words of lengths 1 through 9:";
    for(int i=1;i<=9;i++)std::cout<<' '<<counts[i];
    std::cout<<std::endl;
    // Simultaneously delete windows that do not have both a predecessor and a
    // successor. Every window in a periodic coloring survives every iteration.
    for(int round=1;;round++) {
        std::unordered_map<Overlap,Endpoints,OverlapHash> choices;
        choices.reserve(windows.size());
        for(const auto& w:windows) {
            choices[prefix(w)].outgoing |= 1<<nine_position(w.back());
            choices[suffix(w)].incoming |= 1<<nine_position(w.front());
        }
        const auto prior=windows.size();
        auto kept=std::remove_if(windows.begin(),windows.end(),[&](const Window& w){
            return !has_extension(choices.at(suffix(w)).outgoing,nine_position(w.front())) ||
                   !has_extension(choices.at(prefix(w)).incoming,nine_position(w.back()));
        });
        windows.erase(kept,windows.end());
        std::cout<<"Round "<<round<<": "<<windows.size()<<" windows, "
            <<std::count_if(windows.begin(),windows.end(),full_checkerboard)
            <<" checkerboard"<<std::endl;
        if(windows.size()==prior)break;
    }
    if(windows.size()!=800 || !std::all_of(windows.begin(),windows.end(),full_checkerboard)) {
        std::cerr<<"Two-sided core also contains mixed windows. Use SCCs."<<std::endl; return 2;
    }
    std::cout<<"Every periodic nine-coloring has a full color-1 checkerboard."<<std::endl;
    analyze_core();
}
