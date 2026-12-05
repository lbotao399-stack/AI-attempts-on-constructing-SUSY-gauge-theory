const n=24,make=()=>new Float64Array(n*n); 
function pol(X){
 let B=make(),V=make();for(let i=0;i<n;i++){V[i*n+i]=1;for(let j=i;j<n;j++){let s=0;for(let k=0;k<n;k++)s+=X[k*n+i]*X[k*n+j];B[i*n+j]=B[j*n+i]=s;}}
 for(let w=0;w<12;w++)for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
   let a=B[i*n+i],b=B[i*n+j],d=B[j*n+j];if(Math.abs(b)<1e-13)continue;
   let t=(d-a)/(2*b);t=(t<0?-1:1)/(Math.abs(t)+Math.sqrt(1+t*t));let c=1/Math.sqrt(1+t*t),s=t*c;
   for(let k=0;k<n;k++){if(k!==i&&k!==j){let x=B[k*n+i],y=B[k*n+j];B[k*n+i]=B[i*n+k]=c*x-s*y;B[k*n+j]=B[j*n+k]=s*x+c*y;}
   let x=V[k*n+i],y=V[k*n+j];V[k*n+i]=c*x-s*y;V[k*n+j]=s*x+c*y;}
   B[i*n+i]=a-t*b;B[j*n+j]=d+t*b;B[i*n+j]=B[j*n+i]=0;
 }
 let Z=make(),O=make();
 for(let i=0;i<n;i++)for(let a=0;a<n;a++){let v=0;for(let k=0;k<n;k++)v+=X[i*n+k]*V[k*n+a];Z[i*n+a]=v/Math.sqrt(B[a*n+a]);}
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){let v=0;for(let k=0;k<n;k++)v+=Z[i*n+k]*V[j*n+k];O[i*n+j]=v;}
 return O;
}
const tr=A=>[0,3,6,1,4,7,2,5,8].map(i=>A[i]);
const mm=(A,B)=>Array.from({length:9},(_,p)=>{let i=(p/3)|0,j=p%3;return A[3*i]*B[j]+A[3*i+1]*B[3+j]+A[3*i+2]*B[6+j];});
const E=[1,0,0,0,1,0,0,0,1], idx=(t,k,c)=>(t*2+k)*3+c;
const R=(a,s)=>{const c=Math.cos(s),d=Math.sin(s);return a===0?[1,0,0,0,c,-d,0,d,c]:a===1?[c,0,d,0,1,0,-d,0,c]:[c,-d,0,d,c,0,0,0,1];};
function f(b,j,a,s,th){
const G=R(2,th),A0=j===0?E:G,A1=j===1?E:G,X=make();
for(let u=0;u<4;u++){
 let d=(u+1)%4,cut=u===1?0:u===3?1:-1,Ap=cut===0?A0:cut===1?A1:E;
 let O=mm(Ap,R(a,cut===j?s:0)),P=mm(Ap,R(a,cut===j?-s:0));
 if(cut===1){O=tr(O).map(x=>-x);P=tr(P).map(x=>-x);}
 for(let k=0;k<2;k++)for(let l=0;l<2;l++)for(let c=0;c<3;c++)for(let p=0;p<3;p++){
 const v=3*c+p, o=k===l?(O[v]+P[v])/2:(O[v]-P[v])/2;
 X[idx(u,k,c)*n+idx(d,l,p)]=-o;
 }
 for(let c=0;c<3;c++)X[idx(u,1,c)*n+idx(u,1,c)]=b;
}
const U=pol(X);let g=0;
for(let c=0;c<3;c++)for(let d=0;d<3;d++)g-=U[idx(1,0,c)*n+idx(2,0,d)]*U[idx(3,0,d)*n+idx(0,0,c)]/3;
return g;}
function formula(b){
 const B=1e5,dt=20/B;let ave=0;
 for(let k=0;k<B;k++){let t=(k+.5)*dt,s=b*b+1+t*t,disc=Math.sqrt(s*s-4*b*b),l=2*b/(s+disc),z=l**4,r=1/(1+t*t),A=-z*(2+z)/(1+z);
 ave+=2/(3*Math.PI)*b*r*A/disc*(1/l-b*r+z*(b*r-l))*dt;}
return ave;}
for(const b of [2,4,6])for(const j of [0,1]){
let s=.002, integ=0;for(let k=0;k<40;k++){
 let t=(k+.5)*Math.PI/40;for(let a=0;a<3;a++)integ+=(f(b,j,a,s,t)-f(b,j,a,0,t))*(1-Math.cos(t))/(s*s*40);
}console.log([b,j,integ,formula(b)]);}
