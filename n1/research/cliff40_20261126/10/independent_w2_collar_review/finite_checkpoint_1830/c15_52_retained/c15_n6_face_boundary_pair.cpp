#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
using L=long long; using I=__int128_t;
using namespace std;
constexpr L S=10000000000000000LL;
constexpr int Q=58;
struct B{L l,h;};
struct P{B w,j;};
L floorS(I x){return L(x>=0?x/S:-((-x+S-1)/S));}
L ceilS(I x){return -floorS(-x);}
B add(B a,B b){return {a.l+b.l,a.h+b.h};}
// positive mass times interval score (may straddle zero)
B mulpj(B a,B b){
  if(a.l<0||a.h<a.l||b.h<b.l)throw runtime_error("interval shape");
  return {floorS(I(b.l)*(b.l<0?a.h:a.l)),ceilS(I(b.h)*(b.h>0?a.h:a.l))};
}
P mul(P a,P b){return{mulpj(a.w,b.w),add(mulpj(a.w,b.j),mulpj(b.w,a.j))};}
P add(P a,P b){return{add(a.w,b.w),add(a.j,b.j)};}
struct Factor {vector<int> ids;vector<P> x;};
size_t nrows(int d){size_t z=1;while(d-- >0)z*=Q;return z;}
int main(){
  auto start=chrono::steady_clock::now();int nf,no; if(!(cin>>nf>>no))return 2;
  if(nf>20||no!=6)return 2;
  vector<Factor> f;
  for(int j=0;j<nf;j++){
    int k;cin>>k; if(k<1||k>2)return 2;
    Factor a; a.ids.resize(k);for(auto &u:a.ids)cin>>u;
    a.x.resize(nrows(k));for(auto &b:a.x)cin>>b.w.l>>b.w.h>>b.j.l>>b.j.h;
    f.push_back(move(a));
  }
  vector<int> order(no);for(int &i:order)cin>>i;
  size_t done=0; int maxwidth=0;
  for(int v:order){
    vector<Factor> hold,use;
    set<int> scope;
    for(auto &a:f){
      if(find(a.ids.begin(),a.ids.end(),v)==a.ids.end())hold.push_back(move(a));
      else{scope.insert(a.ids.begin(),a.ids.end());use.push_back(move(a));}
    }
    if(scope.size()>4||!scope.count(v))return 3;
    vector<int> ss(scope.begin(),scope.end());
    ss.erase(find(ss.begin(),ss.end(),v));ss.push_back(v); // v fastest
    maxwidth=max(maxwidth,int(ss.size())-1);
    vector<array<int,4>> strides(use.size());
    for(size_t i=0;i<use.size();i++){
      int m=1;for(auto it=use[i].ids.rbegin();it!=use[i].ids.rend();++it){
        strides[i][find(ss.begin(),ss.end(),*it)-ss.begin()]=m;m*=Q;
      }
    }
    Factor reduced;reduced.ids=ss;reduced.ids.pop_back();
    reduced.x.resize(nrows(reduced.ids.size()));
    for(size_t i=0;i<reduced.x.size();i++){
      int vals[4]={};size_t p=i;
      for(int j=int(reduced.ids.size())-1;j>=0;--j){vals[j]=p%Q;p/=Q;}
      vector<int> bases(use.size()),inc(use.size());
      for(size_t j=0;j<use.size();j++){
        for(size_t k=0;k<reduced.ids.size();k++)bases[j]+=vals[k]*strides[j][k];
        inc[j]=strides[j][reduced.ids.size()];
      }
      P r{};
      for(int z=0;z<Q;z++){
        P a={B{S,S},B{0,0}};
        for(size_t j=0;j<use.size();j++){a=mul(a,use[j].x[bases[j]]);bases[j]+=inc[j];}
        r=add(r,a);
      }
      reduced.x[i]=r;
    }
    done+=reduced.x.size()*Q;
    if(done>100000000)return 4; // degree-three face hard row guard
    hold.push_back(move(reduced));f=move(hold);
    cerr<<"bucket "<<v<<" cumulative rows "<<done<<" width "<<maxwidth<<"\n";
  }
  set<int> cl;for(auto &r:f)for(int v:r.ids)cl.insert(v);
  if(cl.size()!=2)return 5;
  vector<int> ids(cl.begin(),cl.end());
  cout<<ids[0]<<" "<<ids[1]<<"\n";
  for(int x=0;x<Q;x++)for(int y=0;y<Q;y++){
    P a={B{S,S},B{0,0}};
    for(auto &r:f){if(r.ids.size()>2)return 5;
      int k=0;for(int v:r.ids)k=Q*k+(v==ids[0]?x:y);
      a=mul(a,r.x[k]);
    }
    cout<<a.w.l<<" "<<a.w.h<<" "<<a.j.l<<" "<<a.j.h<<"\n";
  }
  cerr<<"elapsed(s) "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<" rows "<<done<<"\n";
}
