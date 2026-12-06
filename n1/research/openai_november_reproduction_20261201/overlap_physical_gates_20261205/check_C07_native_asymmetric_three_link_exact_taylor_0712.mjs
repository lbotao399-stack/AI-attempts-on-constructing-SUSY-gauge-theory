// Exact C07 asymmetric-link geometry, true clover leaves, color and Sylvester checks.
const p=1009, mod=x=>((x%p)+p)%p, range=n=>Array.from({length:n},(_,i)=>i);
function pow(a,n){let z=1;for(;n;n>>=1,a=mod(a*a))if(n&1)z=mod(z*a);return z;}
const inv=x=>pow(mod(x),p-2);
const eq=(a,b)=>a.length===b.length&&a.every((x,i)=>mod(x-b[i])===0);
const dot=(a,b)=>a.reduce((s,x,i)=>mod(s+x*b[i]),0);
const cross=([a,b,c],[d,e,f])=>[mod(b*f-c*e),mod(c*d-a*f),mod(a*e-b*d)];
const mul=([a,...v],[b,...w])=>[mod(a*b-dot(v,w)),...cross(v,w).map((x,i)=>mod(x+a*w[i]+b*v[i]))];
const conj=([a,...v])=>[a,...v.map(x=>mod(-x))], one=[1,0,0,0];
let count=0;
for(const L of [6,12,18,24,54])for(const b of [3,9].filter(q=>L%q===0)){
 const add=(x,j,d)=>x.map((y,i)=>i===j-1?(y+d+L)%L:y);
 const chosen=[[1,b-1,2],[2,2,b-1],[b-1,0,0]];
 const seen=new Set();
 for(const [j,z] of [[2,chosen[0]],[3,chosen[1]],[1,chosen[2]]]){
   if(z[j-1]%b!==b-1||add(z,j,1)[j-1]%b!==0)throw Error('not intercell');
   for(const sign of [-1,1]){const mid=z.map((x,i)=>(2*x+(i===j-1?1:0))%L);if(mid.filter(x=>x%2).length!==1||mid[j-1]%2!==1)throw Error('midpoint parity');seen.add(mid[j-1]%2+':'+j);count++;}
 }
 if(seen.size!==3)throw Error('directions');
 for(const j of [2,3])for(const c of [1,2,3,4]){
   const z=chosen[j===2?0:1], param=2+c;
   const sc=mod((1-param*param)*inv(1+param*param)), sn=mod(2*param*inv(1+param*param));
   const q=[sc,0,0,0];q[c%3+1]=sn;
   const oriented=(x,k,sg)=>sg>0?(k===j&&eq(x,z)?q:one):(k===j&&eq(add(x,k,-1),z)?conj(q):one);
   for(const dx of [-2,-1,0,1,2])for(const dj of [-1,0,1,2])for(const k of [2,3]){
     const x=add(add(z,1,dx),j,dj); let total=[0,0,0];
     for(const seq of [[1,k,-1,-k],[k,-1,-k,1],[-1,-k,1,k],[-k,1,k,-1]]){
       let y=x,g=one;
       for(const l of seq){g=mul(g,oriented(y,Math.abs(l),Math.sign(l)));y=add(y,Math.abs(l),Math.sign(l));}
       if(!eq(y,x))throw Error('open leaf');
       total=total.map((v,i)=>mod(v+g[i+1]));
     }
     const coeff=k===j&&(dj===0||dj===1)?(dx===-1?1:dx===1?-1:0):0;
     if(!eq(total,q.slice(1).map(y=>mod(y*coeff))))throw Error('literal clover');
     count++;
   }
 }
}
for(const a of [[1,0,0],[0,1,0],[0,0,1]])for(const b of [[1,0,0],[0,1,0],[0,0,1]])for(let i=1;i<80;i++){
 const x=[mod(19*i),mod(i*i),mod(i*i*i)];
 if(mod(dot(a,cross(x,b))+dot(cross(a,b),x))!==0)throw Error('color sign');
 count++;
}
const transpose=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const mat=(A,B)=>A.map(r=>transpose(B).map(c=>dot(r,c)));
const add=(A,B,c=1)=>A.map((r,i)=>r.map((x,j)=>mod(x+c*B[i][j])));
const entry=(A,i,j)=>A[i][j];
for(let u=1;u<80;u++)for(let v=1;v<8;v++){
 const den=inv(1+u*u), a=mod((1-u*u)*den),b=mod(2*u*den),V=[[a,b],[-b,a]];
 const U=[[0,1],[-1,0]],I=[[1,0],[0,1]],S=[[v,0],[0,v+1]],X=mat(V,S);
 const W=[[v*u,u*u],[mod(-u*u*u),3*v+u]];
 // On color-spin product the anti-Hermitian color matrix gives the symmetric spin RHS.
 const Y=mat(transpose(V),W), rhs=add(Y,transpose(Y));
 const Z=rhs.map((row,i)=>row.map((y,j)=>mod(y*inv(2*v+i+j))));
 const dS=add(Y,mat(Z,S),-1);
 if(!dS.every((r,i)=>r.every((x,j)=>mod(x+dS[j][i])===0)))throw Error('adjoint polar derivative');
 const dV=mat(V,Z);
 if(!mat(transpose(V),dV).every((r,i)=>eq(r,Z[i])))throw Error('polar tangent');
 const replay=add(mat(dV,S),mat(V,dS));
 if(!replay.every((r,i)=>eq(r,W[i])))throw Error('linear polar decomposition');
 if(!mat(transpose(V),V).every((r,i)=>eq(r,I[i])))throw Error('orthogonality');
 count+=4;
}
// Free Wilson spectral identity, actual AP coarse alias, and Sylvester binomial.
for(let a=0;a<=8;a++)for(let b=0;b<=8;b++)for(let c=0;c<=8;c++)for(let d=0;d<=8;d++){
 const xx=[a,b,c,d].map(z=>z/4), sum=xx.reduce((z,t)=>z+t,0);
 const sq=(sum-1)**2+xx.reduce((z,t)=>z+2*t-t*t,0);
 const prod=xx.reduce((z,t,i)=>z+xx.slice(i+1).reduce((y,u)=>y+t*u,0),0);
 if(sq!==1+2*prod||sq<1||sq>49)throw Error('Wilson polar range');count++;
}
const root=range(p).slice(2).find(r=>[2,3,7].every(q=>pow(r,(p-1)/q)!==1));
for(const N of [6,12,18,24,36,72])for(const b of [3,9].filter(b=>N%b===0)){
 const M=N/b, r=pow(root,(p-1)/(2*N));
 for(const ap of [0,1])for(let k=0;k<N;k++)for(let ell=0;ell<M;ell++){
   const pp=2*k+ap, qq=(2*ell+ap)*b;
   const base=pow(r,((b*pp-qq)%(2*N)+2*N)%(2*N));
   const transl=range(M).reduce((z,B)=>mod(z+pow(base,B)),0);
   if(transl!==(k%M===ell?M:0)||pow(r,pp*N)!==(ap?p-1:1))throw Error('actual coarse Bloch alias');
   count++;
 }
}
for(let a=1;a<=13;a++)for(let b=1;b<=13;b++)for(let k=0;k<=12;k++){
 let sum=0,c=1;
 for(let j=0;j<=k;j++){sum=mod(sum+c*pow(a,j)*pow(b,k-j));c=mod(c*(k-j)*inv(j+1));}
 if(sum!==pow(mod(a+b),k))throw Error('Sylvester binomial');
 count++;
}
// Clifford selection: Tr gamma_mask = 0 for non-scalar.
const cliff=(a,b)=>{let z=1;for(let i=0;i<4;i++)if(a&(1<<i))for(let j=0;j<i;j++)if(b&(1<<j))z=-z;return [z,a^b];};
const tr=(a,b)=>{const [z,m]=cliff(a,b);return m===0?4*z:0;};
for(let f=0;f<201;f++){
 const m=range(16).map(x=>((33*f+17*x+7*x*f*x)%53)-26);
 const raw=m.reduce((z,c,j)=>z+c*(tr(3,j)+tr(12,j)),0)/4;
 if(raw!==-m[3]-m[12])throw Error('literal spin trace');
 count++;
}
console.log(`${count} exact geometry, clover, color, polar, AP alias and Sylvester checks passed.`);
