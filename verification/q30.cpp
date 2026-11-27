#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using U=unsigned __int128;
using V=std::array<int,30>;
constexpr int Q=30, n=120;
constexpr int pats[]={5,10,0,1,2,4,8};
int word[31]{},rd[4][4],dist[n][n],caps[]={0,0,20,14,10,7,6,4,4,3,3};
std::vector<U> packs[11];
int rankcode[16],rowmap[8][16], order[]={4,6,8,5,10,3,9,7,2};
unsigned long long examined=0, survivors=0, bysize[61]{}, pass[61]{}, labeled[61]{};
int prev[20];
inline int pop(int a){return __builtin_popcount(a);}
void globalpacks(int c,int next,int used,U mask){
    if(used==caps[c]){packs[c].push_back(mask);return;}
    int need=caps[c]-used;
    for(int v=next;v<n;++v){
        if(Q-1-v/4<(need-1)*(c-1))break;
        bool ok=true;for(int t=0;t<used;++t)if(dist[prev[t]][v]<=c){ok=false;break;}
        if(!ok)continue;
        prev[used]=v;globalpacks(c,4*(v/4+c-1),used+1,mask|(U(1)<<v));
    }
}
// Maximum-size color 2: the horizontal gaps must alternate 1 and 2.
// There are three possible phases of the columns omitted.
bool max2(const V& a){
    for(int phase=0;phase<3;++phase)for(int r=0;r<4;++r){
        int start=(phase+1)%Q;
        if(a[start]>>r&1)continue;
        int reachable=1<<r;
        for(int t=0;t<20 && reachable;++t){
            int m=t%2==0?1:2;
            int next=(start+m)%Q;
            int allowed=(~a[next])&15;
            if(m==1)reachable=((reachable<<2)|(reachable>>2))&15&allowed;
            else if(reachable){
                int groups=pop(reachable);
                reachable=(groups>=2?15:(~reachable))&allowed;
            }
            start=next;
        }
        if(reachable>>r&1)return true;
    }return false;
}
// Greatest c-class with first selected vertex in one of its allowed columns.
// Record the cyclic endpoints and unit gaps for c=2.
int capacity(const V& a,int c,int stop){
    int best=1;
    for(int f=0;f<Q;++f)for(int row=0;row<4;++row){
        if(a[f]>>row&1)continue;
        // No increasing sequence here can beat the current best.
        if(1+(Q-1-f)/(c-1)<=best)continue;
        signed char dp[30][4][4]{}, prefix[4]{};
        for(int j=f+1;j<Q;++j){
            if(j-c-1>f)for(int s=0;s<4;s++)for(int g=0;g<4;g++)
               prefix[g]=std::max(prefix[g],dp[j-c-1][s][g]);
            for(int r=0;r<4;++r){
                if(a[j]>>r&1)continue;
                int direct=j-f;
                if(direct+rd[row][r]>c)dp[j][r][direct==1?3:0]=2;
                for(int g=0;g<4;g++)if(prefix[g])
                    dp[j][r][g&2]=std::max<int>(dp[j][r][g&2],1+prefix[g]);
                for(int gap=c-1;gap<=c;gap++){
                  int b=j-gap;if(b<=f)continue;
                  for(int s=0;s<4;s++)if(rd[r][s]+gap>c)for(int g=0;g<4;g++)
                    if(dp[b][s][g] && !(gap==1 && (g&1))){
                      auto& z=dp[j][r][(g&2)|(gap==1)];
                      z=std::max<int>(z,1+dp[b][s][g]);
                    }
                }
                int end=Q-j+f;
                if(end+rd[r][row]>c)for(int g=0;g<4;g++)
                    if(end!=1 || !g)best=std::max<int>(best,dp[j][r][g]);
                if(best>=stop)return best;
            }
        }
    }return best;
}
bool canonical(const V& a){
    for(int row=0;row<8;row++)for(int sign:{1,-1})for(int start=0;start<Q;start++){
        if(rowmap[row][a[start]]!=a[0])continue;
        int x=start;
        for(int j=1;j<Q;++j){
            x=(x+sign+Q)%Q;
            int his=rankcode[rowmap[row][a[x]]],my=rankcode[a[j]];
            if(his<my)return false;
            if(his>my)break;
        }
    }return true;
}
// Orbit-stabilizer check against a separate unsymmetrized transfer count.
int orbit_size(const V& a){
    int stabilizer=0;
    for(int r=0;r<8;r++)for(int dir:{1,-1})for(int start=0;start<Q;start++){
        int x=start,j=0;
        for(;j<Q;j++){
            if(rowmap[r][a[x]]!=a[j])break;
            x=(x+dir+Q)%Q;
        }
        stabilizer+=(j==Q);
    }
    if(!stabilizer || (16*Q)%stabilizer)std::abort();
    return 16*Q/stabilizer;
}
void inspect(int weight){
    V a;U I=0;
    for(int j=0;j<Q;j++){a[j]=pats[word[j+1]];I|=U(a[j])<<(4*j);}
    if(!canonical(a))return;
    examined++;bysize[weight]++;labeled[weight]+=orbit_size(a);
    int up=weight+71;
    int bounds[11]{};
    for(int c:order){
        bool maximum;
        if(c==2)maximum=max2(a);
        else maximum=std::any_of(packs[c].begin(),packs[c].end(),[I](U v){return !(I&v);});
        bounds[c]=caps[c]-!maximum;up-=!maximum;
        if(up<120)return;
    }
    for(int c:order)if(bounds[c]<caps[c]){
        int best=capacity(a,c,bounds[c]);up+=best-bounds[c];
        if(up<120)return;
    }
    survivors++;pass[weight]++;std::printf("survivor %d %d ",weight,up);
    for(int m:a)std::printf("%x",m);
    std::printf("\n");std::fflush(stdout);
}
bool dominates(int a,int b,int c){return (a|b|c|((b<<1)&15)|(b>>3)|(b>>1)|((b&1)<<3))==15;}
void neck(int t,int p,int weight){
    if(weight+2*(Q+1-t)<49)return;
    if(t>Q){
        if(Q%p)return;
        int a=pats[word[Q]],b=pats[word[1]];
        if(!(a&b)&&dominates(pats[word[Q-1]],a,b)&&dominates(a,b,pats[word[2]]))inspect(weight);
        return;
    }
    int lower=word[t-p];
    for(int z=lower;z<7;z++){
        int b=pats[word[t-1]],m=pats[z];
        if((b&m)||(t>=3&&!dominates(pats[word[t-2]],b,m)))continue;
        word[t]=z;neck(t+1,z==lower?p:t,weight+pop(m));
    }
}
int main(){
    for(int i=0;i<7;++i)rankcode[pats[i]]=i;
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)rd[a][b]=std::min(std::abs(a-b),4-std::abs(a-b));
    for(int a=0;a<n;a++)for(int b=0;b<n;b++){int x=std::abs(a/4-b/4);dist[a][b]=rd[a%4][b%4]+std::min(x,Q-x);}
    for(int r=0;r<8;r++)for(int mask:pats)for(int a=0;a<4;a++)if(mask>>a&1)
        rowmap[r][mask]|=1<<((r%4+(r<4?a:-a)+4)%4);
    V empty{};for(int c=2;c<=10;c++){
        if(capacity(empty,c,100)!=caps[c])return 7;
    }
    for(int c=3;c<=10;c++){globalpacks(c,0,0,0);std::printf("global %d %zu\n",c,packs[c].size());std::fflush(stdout);}
    word[1]=0;neck(2,1,2);
    std::printf("Examined %llu orbits. Survivors %llu\n",examined,survivors);
    for(int w=49;w<=60;w++)std::printf("class %d %llu %llu %llu\n",w,bysize[w],pass[w],labeled[w]);
}
