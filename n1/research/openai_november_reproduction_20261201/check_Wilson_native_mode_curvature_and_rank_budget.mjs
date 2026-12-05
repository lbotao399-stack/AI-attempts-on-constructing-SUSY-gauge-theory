let checks=0;
for(const p of [1009,1013,1021]){
 const m=x=>((x%p)+p)%p,ii=Array.from({length:p},(_,j)=>j).find(j=>m(j*j)===p-1);
 const inv=x=>{if(!m(x))throw Error('denominator');let q=p-2,z=1;for(x=m(x);q;q>>=1,x=m(x*x))if(q&1)z=m(z*x);return z;}, i2=inv(2);
 const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
 const prod=(A,B)=>A.map(r=>B[0].map((_,j)=>m(r.reduce((v,a,k)=>v+a*B[k][j],0))));
 const kr=(A,B)=>A.flatMap(r=>B.map(s=>r.flatMap(a=>s.map(b=>m(a*b)))));
 const sx=[[0,1],[1,0]],sy=[[0,-ii],[ii,0]],sz=[[1,0],[0,-1]],I=[[1,0],[0,1]];
 const g=[kr(sx,I),kr(sy,I),kr(sz,sx),kr(sz,sy)];
 const add=(a,b)=>a.map((v,i)=>m(v+b[i])),sc=(k,a)=>a.map(v=>m(k*v)),sub=(a,b)=>add(a,sc(-1,b));
 const ok=(x,s)=>{if(!x)throw Error(s+" "+p);checks++;};
 const same=(a,b,s)=>a.forEach((v,i)=>ok(m(v)===m(b[i]),s+" "+i));
 for(const L of [2,3]){
  const n=L**4,dim=12*n, id=(x,s,c)=>12*x+3*s+c;
  for(let seed=1;seed<=3;seed++){
   const U=Array.from({length:n},(_,x)=>Array.from({length:4},(_,a)=>{
    let h=m((x*3+a+7*seed)*inv(137));while(!m(1+h*h))h=m(h+1);
    const d=inv(1+h*h),c=m((1-h*h)*d),s=m(2*h*d),C=m(c*c-s*s),S=m(2*c*s);
    const ax=(x+a+seed)%3,b=(ax+1)%3,j=(ax+2)%3,A=[[0,0,0],[0,0,0],[0,0,0]];
    A[ax][ax]=1;A[b][b]=C;A[j][j]=C;A[b][j]=m(-S);A[j][b]=S;return A;
   }));
   function step(x,a,s){
    const k=L**a,z=Math.floor(x/k)%L, y=x+k*((z+s+L)%L-z);
    const sign=a===3&&((s===1&&z===L-1)||(s===-1&&z===0))?-1:1;
    return [y,s===1?U[x][a]:tr(U[y][a]),sign];
   }
   function T(a,s,v){const w=new Array(dim);for(let x=0;x<n;x++){
    const [y,A,t]=step(x,a,s);
    for(let s=0;s<4;s++)for(let c=0;c<3;c++)w[id(x,s,c)]=m(t*A[c].reduce((r,a,j)=>r+a*v[id(y,s,j)],0));
   }return w;}
   function G(a,v){const w=new Array(dim);for(let x=0;x<n;x++)for(let s=0;s<4;s++)for(let c=0;c<3;c++)w[id(x,s,c)]=m(g[a][s].reduce((r,a,j)=>r+a*v[id(x,j,c)],0));return w;}
   const W=(a,v)=>sub(v,sc(i2,add(T(a,1,v),T(a,-1,v)))),S=(a,v)=>sc(-ii*i2,sub(T(a,1,v),T(a,-1,v)));
   const Wt=v=>[0,1,2,3].reduce((y,a)=>add(y,W(a,v)),new Array(dim).fill(0));
   const K=v=>[0,1,2,3].reduce((y,a)=>add(y,G(a,S(a,v))),new Array(dim).fill(0));
   const mu=m(seed*inv(13)), D=(v,sg)=>add(add(sc(-mu,v),Wt(v)),sc(sg*ii,K(v)));
   let rng=743*seed+L;const v=Array.from({length:dim},()=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return m(rng>>>9);});
   let exp=add(add(sc(mu*mu,v),sc(2*(1-mu),Wt(v))),sc(ii,sub(Wt(K(v)),K(Wt(v)))));
   for(let a=0;a<4;a++){
    same(S(a,S(a,v)),sub(sc(2,W(a,v)),W(a,W(a,v))),"directional Wilson square");
    for(let b=a+1;b<4;b++){
     const AC=add(W(a,W(b,v)),W(b,W(a,v)));
     const de=u=>sub(u,T(a,1,u)), da=u=>sub(u,T(a,-1,u));
     same(AC,sc(i2,add(da(de(W(b,v))),W(b,da(de(v))))),"ordered anticommutator");
     exp=add(exp,add(AC,G(a,G(b,sub(S(a,S(b,v)),S(b,S(a,v)))))));
     for(const sa of [-1,1])for(const sb of [-1,1])for(let x=0;x<n;x++){
      const [y,A,s1]=step(x,a,sa),[z,B,s2]=step(y,b,sb),[q,C,t1]=step(x,b,sb),[zz,E,t2]=step(q,a,sa);
      ok(z===zz&&s1*s2===t1*t2,"both loops share endpoint & true AP seam");
      const P=prod(prod(A,B),tr(prod(C,E))),base=prod(C,E),R=prod(P.map((r,i)=>r.map((u,j)=>m(u-(i===j)))),base);
      const diff=prod(A,B).map((r,i)=>r.map((u,j)=>m(u-base[i][j])));
      same(R.flat(),diff.flat(),"actual oriented plaquette curvature commutator");
     }
    }
   }
   same(D(D(v,1),-1),exp,"complete D dagger D curvature expansion");
  }
 }
}
for(let L=2;L<=9;L++){
 const sites=L**4;
 for(let seed=1;seed<=11;seed++){
  const r=4, F=Array.from({length:r},(_,j)=>(j*(seed+1)+seed)%sites), B=new Set(Array.from({length:seed},(_,i)=>(i*i+2*seed)%sites));
  const add=(x,y)=>{let z=0,s=1;for(let a=0;a<4;a++){z+=((x+y)%L)*s;x=Math.floor(x/L);y=Math.floor(y/L);s*=L;}return z;};
  let sum=0;for(let a=0;a<sites;a++)for(const x of F)sum+=B.has(add(x,a))?1:0;
  if(sum!==r*B.size)throw Error("translation projection trace budget");checks++;
 }
}
console.log(checks+" exact native Wilson curvature/AP and finite-rank translation budget assertions passed.");
