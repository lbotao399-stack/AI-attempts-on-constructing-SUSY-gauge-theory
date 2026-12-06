// Exact Grassmann coefficient over F_101.
const M=x=>(x%101+101)%101;let count=0,seed=1;
const rnd=()=>{seed=(1664525*seed+1013904223)>>>0;return seed%101;};
function check(x){if(!x)throw Error('identity '+count);count++;}
function pop(b){let k=0;while(b){b&=b-1;k++;}return k;}
function sign(a,b){let p=0;while(a){let j=a&-a;p^=pop(b&(j-1))&1;a^=j;}return p?-1:1;}
function pf(A,I){if(!I.length)return 1;if(I.length%2)return 0;let t=0;for(let j=1;j<I.length;j++)t+=(-1)**(j+1)*A[I[0]][I[j]]*pf(A,I.filter((_,a)=>a!==0&&a!==j));return M(t);}
function det(A){if(!A.length)return 1;return M(A[0].reduce((q,x,j)=>q+(-1)**j*x*det(A.slice(1).map(row=>row.filter((_,l)=>l!==j))),0));}
for(let k=0;k<=3;k++)for(let l=0;l<=3;l++)
for(let r=0;r<=2;r++)for(let s=0;s<=2;s++)for(let rep=0;rep<3;rep++){
 const n=r+k+l+s,I=[...Array(n).keys()]; if(n%2)continue;
 const side=i=>i<r+k,eq=i=>i>=r&&i<r+k+l,make=()=>I.map(()=>I.map(()=>0)),A=make(),B=make(),D=make();
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
  const hasE=eq(i)||eq(j),internal=side(i)===side(j),x=rnd(),y=!internal&&(eq(i)!==eq(j))?0:x;
  A[i][j]=y;A[j][i]=-y;
  if(hasE&&internal){B[i][j]=-y;B[j][i]=y;}
  D[i][j]=A[i][j]+B[i][j];D[j][i]=-D[i][j];
 }
 let coeff=0;const full=(1<<n)-1;
 for(let mask=0;mask<=full;mask++){
  if(pop(mask)%2)continue;let comp=full^mask;
  coeff=M(coeff+sign(mask,comp)*pf(B,I.filter(i=>mask>>i&1))*pf(A,I.filter(i=>comp>>i&1)));
 }
 check(coeff===pf(D,I));
 const el=I.filter(i=>eq(i)&&side(i)).reverse(),er=I.filter(i=>eq(i)&&!side(i)),o=I.filter(i=>!eq(i));
 check(coeff===(k===l?M(det(el.map(i=>er.map(j=>D[i][j])))*pf(D,o)):0));
}
console.log(count+' exact Wick convolution and reflected determinant checks');