import assert from 'node:assert/strict';
let ncheck=0;
const C=(b)=>{assert.ok(b);++ncheck};
const E=(a,b)=>{assert.equal(a,b);++ncheck};
const pop=x=>x.toString(2).replaceAll('0','').length;
const bits=(x,n)=>Array.from({length:n},(_,k)=>k).filter(k=>x>>k&1);
const K=10n**12n;
for(let trial=0;trial<5;trial++){
  const clock=[0,36,9,13,22,61,67].map((x,i)=>i<2?x:x+(trial*i)%3);
  const n=5,full=(1<<n)-1;
  const vertex=(x)=>x<3?0:x<6?1:2+(x-6>>1);
  const dist=(a,b)=>Math.min(Math.abs(clock[a]-clock[b]),72-Math.abs(clock[a]-clock[b]));
  const kernel=(x,y)=>{
    const i=vertex(x),j=vertex(y);
    return i===j?0n:BigInt((Math.floor(2000/(1+dist(i,j))**3)+1)*
      (1+((x+1)*(y+7)+trial*(x+3)*(y+1))%7)*(((x*3+y+trial)&1)?-1:1));
  };
  const coeff=j=>((j+trial)&1?1n:-1n)*BigInt(1+j);
  const Z=new Map(),Y=new Map(),W=new Map(),B=new Map(),cache=new Map();
  function evalFixture(mask,marks){
    const key=2*mask+Number(marks); if(cache.has(key))return cache.get(key);
    const active=bits(mask,n),ids=(marks?[0,1,2,3,4,5]:[]);
    for(const j of active)ids.push(6+2*j,7+2*j);
    const vv=(marks?[0,1]:[]).concat(active.map(j=>j+2));
    const coef=active.reduce((a,j)=>a*coeff(j),1n);
    let total=0n,conn=0n;
    function visit(stubs,edges,w){
      if(!stubs.length){
        total+=w;
        if(!vv.length)return;
        const seen=new Set([vv[0]]);
        for(let k=0;k<vv.length;k++)for(const [i,j] of edges)
          if(seen.has(i)||seen.has(j)){seen.add(i);seen.add(j)}
        if(seen.size!==vv.length)return;
        conn+=w;
        const intern=edges.filter(([i,j])=>i>=2&&j>=2);
        const groups=[];
        const left=new Set(active.map(j=>j+2));
        while(left.size){
          const cc=new Set([left.values().next().value]);
          for(let k=0;k<active.length;k++)for(const [i,j] of intern)
            if(cc.has(i)||cc.has(j)){cc.add(i);cc.add(j)}
          for(const i of cc)left.delete(i);
          groups.push(cc);
        }
        if(marks && active.length){
          const d=edges.filter(([i,j])=>i<2&&j<2).length,q=groups.length;
          const wCross=edges.filter(([i,j])=>(i<2)!==(j<2));
          E(wCross.length,6-2*d); C(q>=1&&q<=3-d);
          C(6-d-q>=3);
          for(const cc of groups){
            const e=wCross.filter(([i,j])=>cc.has(i)||cc.has(j));
            C(e.length>=2&&e.length%2===0);
          }
        } else if(!marks && active.length>=2) C(edges.length>=active.length);
        return;
      }
      for(let j=1;j<stubs.length;j++){
        const z=kernel(stubs[0],stubs[j]);
        if(!z)continue;
        visit(stubs.slice(1,j).concat(stubs.slice(j+1)),
          edges.concat([[vertex(stubs[0]),vertex(stubs[j])]]),w*z*(j%2?1n:-1n));
      }
    }
    visit(ids,[],coef);
    const out=[total,conn];cache.set(key,out);return out;
  }
  for(let m=0;m<=full;m++){
    const [zt,w]=evalFixture(m,false),[yt,b]=evalFixture(m,true);
    W.set(m,w);B.set(m,b);
    let zz=zt,yy=yt;
    for(let a=(m-1)&m; a!==m && m; a=(a-1)&m){
      const [za]=evalFixture(a,false),[ya]=evalFixture(a,true);
      const inert=K**BigInt(pop(m)-pop(a));
      zz+=inert*za; yy+=inert*ya;
      if(!a)break;
    }
    Z.set(m,zz);Y.set(m,yy);
    if(m!==0){
      for(const a of bits(m,n)){
        const v=1<<a,rest=m^v;
        let rhs=K*Z.get(rest);
        for(let t=m;t;t=(t-1)&m)if((t&v)&&t!==v)rhs+=W.get(t)*Z.get(m^t);
        E(zz,rhs);
        C(2n*zz>=K*Z.get(rest)&&2n*zz<=3n*K*Z.get(rest));
      }
    }
    let rhs=B.get(0)*zz;
    for(let t=m;t;t=(t-1)&m)rhs+=B.get(t)*Z.get(m^t);
    E(yy,rhs);
  }
}
for(let d=0;d<=2;d++)for(let q=1;q<=3-d;q++){
  const N=155n,H=11n,R=7n,m=3-d-q;
  E(N**BigInt(9-3*d)*R**BigInt(q),
    N**BigInt(3*q+3*m)*R**BigInt(q));
  E(H**BigInt(3*(6-2*d-q)),H**BigInt(3*q+6*m));
  C(6*(9-3*d)<= (18-6*d-q)*4); // h=N^(2/3) is more than sufficient before the integer -1/3 comparison
  C(3*(9-3*d)+1<= (18-6*d-q)*2); // h=N^(2/3): exponent at most -1/3
}
console.log({checks:ncheck});
