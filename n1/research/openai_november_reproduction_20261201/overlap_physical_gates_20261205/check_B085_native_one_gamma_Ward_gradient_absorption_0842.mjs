// Actual AP local shifts over F_p, with Gaussian-unit Clifford matrices.
const p=1009,m=x=>((x%p)+p)%p, ii=Array.from({length:p},(_,i)=>i).find(i=>m(i*i)===p-1);
const pw=(a,n)=>n?m(pw(m(a*a),n>>1)*(n&1?a:1)):1;
const inv=n=>pw(m(n),p-2), half=inv(2);
const C=(n,f)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>m(f(i,j))));
const I=C(3,(i,j)=>i===j?1:0),S=(q,a)=>a.map(r=>r.map(v=>m(q*v))),T=a=>C(a.length,(i,j)=>a[j][i]);
const dot=(a,b)=>m(a.reduce((s,v,i)=>s+v*b[i],0));
const rot=([a,b,c,d])=>{const f=m(a*a+b*b+c*c+d*d);return !f?I:S(inv(f),[[a*a+b*b-c*c-d*d,2*(b*c-a*d),2*(b*d+a*c)],[2*(b*c+a*d),a*a-b*b+c*c-d*d,2*(c*d-a*b)],[2*(b*d-a*c),2*(c*d+a*b),a*a-b*b-c*c+d*d]])};
const k=(a,b)=>C(4,(i,j)=>a[i>>1][j>>1]*b[i&1][j&1]);
const X=[[0,1],[1,0]],Y=[[0,m(-ii)],[ii,0]],Z=[[1,0],[0,p-1]],E=[[1,0],[0,1]];
const G=[k(X,E),k(Y,E),k(Z,X),k(Z,Y)];
const N=4,V=N**4, ind=(x,s,c)=>12*x+3*s+c,L=V*12;
const F=f=>Array.from({length:L},(_,i)=>m(f(i)));
const fs=(q,a)=>F(i=>q*a[i]), add=(a,b)=>F(i=>a[i]+b[i]),sub=(a,b)=>F(i=>a[i]-b[i]);
const comm=(a,b,v)=>sub(a(b(v)),b(a(v)));
let n=0;
const check=b=>{if(!b)throw Error("native gradient identity");n++};
const eq=(a,b)=>{for(let j=0;j<L;j++)check(a[j]===b[j]);};
for(let f=1;f<=9;f++){
 const U=Array.from({length:V},(_,x)=>Array.from({length:4},(_,i)=>rot(Array.from({length:4},(_,j)=>1+(7*f+19*x+31*i+13*j+j*x*f+i*i*j)%97))));
 function Sh(i,d,v){return F(l=>{const x=Math.floor(l/12),a=l%3,s=Math.floor((l%12)/3),z=(x>>>(2*i))&3,y=x+((((z+d+N)%N)-z)<<(2*i)),ph=i===0&&(z+d<0||z+d>=N)?-1:1;
   const u=d>0?U[x][i]:T(U[y][i]);return ph*(u[a][0]*v[ind(y,s,0)]+u[a][1]*v[ind(y,s,1)]+u[a][2]*v[ind(y,s,2)]);
 });}
 const gamma=(i,v)=>F(l=>{const x=Math.floor(l/12),s=Math.floor((l%12)/3),c=l%3;return G[i][s].reduce((o,a,j)=>o+a*v[ind(x,j,c)],0);});
 const Li=(i,z)=>sub(z,fs(half,add(Sh(i,1,z),Sh(i,-1,z))));
 const a=(i,z,d=1)=>sub(z,Sh(i,d,z)), dj=(j,z)=>fs(half,sub(Sh(j,1,z),Sh(j,-1,z)));
 const v=F(l=>l*l+f*l+f);let c2=F(()=>0),diag=F(()=>0);
 const A=z=>[0,1,2,3].reduce((o,i)=>add(o,gamma(i,dj(i,z))),F(()=>0));
 for(let i=0;i<4;i++){
   diag=add(diag,dj(i,dj(i,v)));
   for(let j=0;j<4;j++)if(i!==j){
     const B=z=>comm(y=>a(i,y), y=>dj(j,y),z);
     const Bs=z=>comm(y=>a(i,y,-1), y=>dj(j,y),z);
     const left=gamma(j,comm(y=>Li(i,y), y=>dj(j,y),v));
     const right=fs(half,add(a(i,gamma(j,B(v)),-1),Bs(gamma(j,a(i,v)))));
     eq(left,right);
     if(i<j)c2=sub(c2,gamma(i,gamma(j,comm(y=>dj(i,y),y=>dj(j,y),v))));
   }
 }
 eq(c2,sub(diag,A(A(v))));
}
console.log(`${n} exact native AP one-gamma gradient and two-gamma directional identities.`);
