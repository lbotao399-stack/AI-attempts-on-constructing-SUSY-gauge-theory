// Native AP Wilson finite-field replay and exact weighted path checks.
const P=1009, M=x=>((x%P)+P)%P;
const pow=(a,n)=>{let z=1;for(;n;n>>=1,a=M(a*a))if(n&1)z=M(z*a);return z;};
const inv=x=>{if(!M(x))throw Error("zero pivot");return pow(M(x),P-2);};
const ii=Array.from({length:P},(_,x)=>x).find(x=>M(x*x)===P-1);
const Z=(n,m)=>Array.from({length:n},()=>Array(m).fill(0));
const eye=n=>Z(n,n).map((r,i)=>(r[i]=1,r));
const add=(A,B,sg=1)=>A.map((r,i)=>r.map((u,j)=>M(u+sg*B[i][j])));
const mm=(A,B)=>{const C=Z(A.length,B[0].length);for(let i=0;i<A.length;i++)for(let k=0;k<B.length;k++)if(A[i][k])for(let j=0;j<B[0].length;j++)if(B[k][j])C[i][j]=M(C[i][j]+A[i][k]*B[k][j]);return C;};
function inverse(A) { const n=A.length,X=A.map((r,i)=>r.concat(eye(n)[i]));
 for(let j=0;j<n;j++){let i=j;while(i<n&&!X[i][j])i++;if(i===n)throw Error("singular");[X[i],X[j]]=[X[j],X[i]];
 const y=inv(X[j][j]);for(let k=j;k<2*n;k++)X[j][k]=M(X[j][k]*y);
 for(let i=0;i<n;i++)if(i!==j&&X[i][j]){const y=X[i][j];for(let k=j;k<2*n;k++)X[i][k]=M(X[i][k]-y*X[j][k]);}}
 return X.map(r=>r.slice(n)); }
const diag=(A,B)=>Z(A.length+B.length,A[0].length+B[0].length).map((r,i)=>r.map((_,j)=>i<A.length&&j<A[0].length?A[i][j]:i>=A.length&&j>=A[0].length?B[i-A.length][j-A[0].length]:0));
const tr=A=>A.reduce((r,a,i)=>M(r+a[i]),0), trans=A=>A[0].map((_,i)=>A.map(r=>r[i]));
const pick=(A,I,J)=>I.map(i=>J.map(j=>A[i][j]));
let checks=0;
function equal(a,b,tag){if(JSON.stringify(a)!==JSON.stringify(b))throw Error(tag);checks+=Array.isArray(a)?a.flat(5).length:1;}
const ten=(A,B)=>A.flatMap(r=>B.map(s=>r.flatMap(x=>s.map(y=>M(x*y)))));
const x=[[0,1],[1,0]], y=[[0,M(-ii)],[ii,0]],z=[[1,0],[0,P-1]],Id=eye(2);
const gs=[ten(x,Id),ten(y,Id),ten(z,x),ten(z,y)];
for(let a=0;a<4;a++)for(let b=0;b<4;b++) equal(add(mm(gs[a],gs[b]),mm(gs[b],gs[a])),eye(4).map(r=>r.map(x=>2*(a===b)*x)),"Clifford");
const dims=[6,2,1,1], points=Array.from({length:12},(_,i)=>[i>>1,i&1,0,0]);
const site=a=>2*a[0]+a[1], idx=(a,g,c)=>12*site(a)+3*g+c;
const move=(a,k,d)=>a.map((v,i)=>i===k?(v+d+dims[i])%dims[i]:v);
const R1=[[1,0,0],[0,0,P-1],[0,1,0]],R2=[[0,0,1],[0,1,0],[P-1,0,0]],R3=mm(R1,R2),C=eye(3);
for(const r of [R1,R2,R3])equal(mm(r,trans(r)),C,"adjoint");
const key=(a,k)=>site(a)+":"+k;
const mass=inv(6);
function wilson(L){let map=new Map(L.map(([a,k,r])=>[key(a,k),r])),n=12*points.length,D=eye(n).map(r=>r.map(u=>M(u*(mass+4))));let seams=0;
 for(const a of points)for(let k=0;k<4;k++)for(const o of [1,-1]){
  let b=move(a,k,o),seam=k===0&&(o===1?a[0]===dims[0]-1:a[0]===0),R=map.get(key(o===1?a:b,k))??C;
  if(seam&&R!==C)seams++;
  if(o===-1)R=trans(R);
  for(let g=0;g<4;g++)for(let h=0;h<4;h++)for(let c=0;c<3;c++)for(let d=0;d<3;d++)
   D[idx(a,g,c)][idx(b,h,d)]=M(D[idx(a,g,c)][idx(b,h,d)]-(seam?-1:1)*M(inv(2)*((g===h?1:0)-o*gs[k][g][h]))*R[c][d]);
 }
 return [D,seams];}
const endpoints=(a,k)=>[a,move(a,k,1)].flatMap(b=>Array.from({length:12},(_,u)=>12*site(b)+u));

const C4=mm(gs[0],gs[2]);
for(let i=0;i<4;i++)equal(add(mm(C4,gs[i]),mm(trans(gs[i]),C4)),Z(4,4),"charge Clifford");
const Cs=Z(144,144);
for(let q=0;q<12;q++)for(let g=0;g<4;g++)for(let h=0;h<4;h++)for(let c=0;c<3;c++)Cs[12*q+3*g+c][12*q+3*h+c]=C4[g][h];
function pf(K){
 const A=K.map(r=>r.slice()),n=A.length;let p=1;
 for(let j=0;j<n;j+=2){
  let k=j+1;while(k<n&&!A[j][k])k++;if(k===n)return 0;
  if(k!==j+1){[A[k],A[j+1]]=[A[j+1],A[k]];for(let r=0;r<n;r++)[A[r][k],A[r][j+1]]=[A[r][j+1],A[r][k]];
   p=M(-p);}
  const d=A[j][j+1],z=inv(d);p=M(p*d);
  for(let r=j+2;r<n;r++)for(let c=r+1;c<n;c++){
   A[r][c]=M(A[r][c]+z*M(A[j+1][c]*A[j][r]*(-1)+A[j][c]*A[j+1][r]));
   A[c][r]=M(-A[r][c]);
  }
 }
 return p;
}
const [D0]=wilson([]),K0=mm(Cs,D0),G0=inverse(K0),orient=pf(K0);if(!orient)throw Error("free vacuum");
const loc=(t)=>Array.from({length:24},(_,i)=>24*t+i);
const SA=loc(1),SB=loc(3), aux=SA.concat(SB), nAux=aux.length;
const [g,h]=Array.from({length:16},(_,i)=>[i>>2,i%4]).find(([a,b])=>G0[idx([0,0,0,0],a,0)][idx([2,0,0,0],b,0)]);
const marks=[...C.map((_,c)=>idx([0,0,0,0],g,c)),...C.map((_,c)=>idx([2,0,0,0],h,c))];
const all=aux.concat(marks), n=all.length,cut=i=>i>=24&&i<48||i>=51?1:0;
const cof=(V,lambda)=>{
 const Q=Z(n+nAux,n+nAux);
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)Q[i][j]=M(G0[all[i]][all[j]]*(cut(i)===cut(j)?1:lambda));
 for(let i=0;i<nAux;i++)Q[i][n+i]=1,Q[n+i][i]=P-1;
 for(let i=0;i<nAux;i++)for(let j=0;j<nAux;j++)Q[n+i][n+j]=V[i][j];
 return pf(Q);
};
const R4=mm(R2,R1);const group=[C,[[1,0,0],[0,P-1,0],[0,0,P-1]],[[P-1,0,0],[0,1,0],[0,0,P-1]],[[P-1,0,0],[0,P-1,0],[0,0,1]]];
const act=(Q,R)=>mm(mm(Q,R),trans(Q));
const family=(t,R,Q)=>[[[t,0,0,0],1,act(Q,R)],[[t,1,0,0],1,act(Q,t===1?R2:R4)]];
if(JSON.stringify(mm(R1,R2))===JSON.stringify(mm(R2,R1)))throw Error("commuting island probe");
const variants=[];
for(const Q of group)for(const S of group){
 const [D]=wilson(family(1,R1,Q).concat(family(3,R3,S)));
 const K=mm(Cs,D), V=pick(add(K,K0,-1),aux,aux);
 equal(trans(K),K.map(r=>r.map(x=>M(-x))),"native skew Wilson");
 variants.push(V);
 const pk=pf(K);if(!pk)throw Error("singular test point");
 const G=inverse(K), direct=M(pk*inv(orient)*pf(pick(G,marks,marks)));
 equal(cof(V,1),direct,"exact generating Pfaffian vs original AP cofactor");
}
const vs=Array.from({length:14},(_,i)=>i+1);
const mat=vs.map(t=>vs.map((_,j)=>pow(t,2*j+1)));
const MI=inverse(mat),Poly=ys=>mm(MI,ys.map(v=>[v])).flat();
const vals=variants.map(V=>vs.map(a=>cof(V,a)));
const coefficients=vals.map(Poly);
for(let i=0;i<variants.length;i++){
 for(const lambda of [0,2,15,17,21,-3]){
  equal(cof(variants[i],lambda),M(coefficients[i].reduce((v,c,j)=>M(v+c*pow(lambda,2*j+1)),0)),"crossing count odd polynomial");
 }
}
const avg=coefficients[0].map((_,j)=>M(inv(16)*coefficients.reduce((z,x)=>M(z+x[j]),0)));

if(!avg[1])throw Error("missing nonzero annealed three-cross coefficient");
equal(avg[0],0,"no single-cross adjoint singlet");

// Nonzero fixed-field one-cross control with the same color-invariant free Wick rule.
// Here local covariance pairs x_c with y_c, and the cross covariance only pairs
// the two x triplets. Each local y-bivector acts like a single perturbation.
const Qa=(Q)=>{const F=[[0,0,0],[0,0,1],[0,P-1,0]];return act(Q,F);};
function toy(Q,R,lambda){
 const Zz=Z(18,18);
 const edge=(a,b,z)=>{Zz[a][b]=M(z);Zz[b][a]=M(-z);};
 for(let i=0;i<3;i++){
  edge(i,3+i,1);edge(6+i,9+i,1);edge(i,6+i,lambda);
  edge(3+i,12+i,1);edge(9+i,15+i,1);
 }
 const A=Qa(Q),B=Qa(R);
 for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){edge(12+i,12+j,A[i][j]);edge(15+i,15+j,B[i][j]);}
 return M(-pf(Zz));
}
const ts=[1,2,3], tMap=inverse(ts.map(x=>[x,pow(x,3),pow(x,5)]));
const tc=(q,r)=>mm(tMap,ts.map(t=>[toy(q,r,t)])).flat();
const tc0=tc(C,C), TCs=group.flatMap(Q=>group.map(R=>tc(Q,R))),ta=tc0.map((_,j)=>M(inv(16)*TCs.reduce((v,x)=>M(v+x[j]),0)));
if(!tc0[0]||!ta[1])throw Error("degenerate abstract control");
equal(ta[0],0,"abstract inherited rotation cancels a real fixed-field one-cross");
console.log(JSON.stringify({checks,toyFixed:tc0,toyAverage:ta,prime:P,nativeDimension:K0.length,noncommutingBlocks:2,orientationPairs:variants.length,fixedFieldOneCross:coefficients[0][0],averageOneCross:avg[0],averageThreeCross:avg[1],averageFiveCross:avg[2]}));
