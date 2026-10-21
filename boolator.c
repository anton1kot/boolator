#include <stdio.h>
#include <ctype.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <stdlib.h>
#include <stdbool.h>
/*
! - not
* - and
+ - or
^ - xor
= - эквивалентность
> - импликация
< - коимпликация
/ - стрелка пирса ↓
| - штрих Шеффера
*/

int value(int* i, const char* exp, int last) {
    if (*i >= (int)strlen(exp)) {
        return last;
    }

    if (exp[*i] == ')') {
        (*i)++;
        return last;
    }
    if (exp[*i] == '(') {
            (*i)++;
            int val = value(i, exp, 0);
            return value(i,exp,val);
    }
    // Ждём операнд
    if (last == 3) {
        if (isdigit(exp[*i])) {
            last = exp[*i] - '0';
            (*i)++;
            return last;
        }
        else if (exp[*i] == '!') {
            (*i)++;
            int val = value(i, exp, 3);
            return !val;
        }
        else if (exp[*i] == '(') {
            (*i)++;
            int val = value(i, exp, 0);
            return val;
        }
        (*i)++;
        return value(i, exp, 3);
    }
    
    // Цифра
    if (isdigit(exp[*i])) {
        last = exp[*i] - '0';
        (*i)++;
        return value(i, exp, last);
    }
    
    // Оператор '+' (OR)
    if (exp[*i] == '+') {
        (*i)++;
        int right = value(i, exp, 0);
        last = last || right;
        return value(i, exp, last);
    }

    // Оператор '^' (XOR)
    if (exp[*i] == '^') {
        (*i)++;
        int right = value(i, exp, 3);
        last = last ^ right;
        return value(i, exp, last);
    }

    // Оператор '|' (NAND)
    if (exp[*i] == '|') {
        (*i)++;
        int right = value(i, exp, 3);
        last = last && right;
        return value(i, exp, ! last);
    }

    // Оператор '↓' (NOR)
    if (exp[*i] == '/') {
        (*i)++;
        int right = value(i, exp, 3);
        last = last || right;
        return value(i, exp, ! last);
    }
    
    // Оператор '!' (NOT)
    if (exp[*i] == '!') {
        (*i)++;
        int val = value(i, exp, 3);
        return !val;
    }
    
    // Оператор '*' (AND)
    if (exp[*i] == '*') {
        (*i)++;
        int right = value(i, exp, 3);
        last = last && right;
        return value(i, exp, last);
    }
    
    // Оператор '>' (impl)
    if (exp[*i] == '>') {
        (*i)++;
        int right = value(i, exp, 3);
        last = ! last || right;
        return value(i, exp, last);
    }

    // Оператор '<' (coimpl)
    if (exp[*i] == '<') {
        (*i)++;
        int right = value(i, exp, 3);
        last = last && ! right;
        return value(i, exp, last);
    }

    // Оператор '=' (equal)
    if (exp[*i] == '=') {
        (*i)++;
        int right = value(i, exp, 3);
        last = (last == right);
        return value(i, exp, last);
    }
    (*i)++;
    return value(i, exp, last);
}

void bin(char * st, int bn, int blen){
    int *bq = &bn;
    int j = 0;
    uint32_t *bp = bq;
    *bp = *bp << (sizeof(*bp)*8-blen);
    for(int i = 0;i<blen;i++){
        st[j]=(*bp>>((sizeof(*bp)*8-1))) + '0';
        j++;
        *bp = *bp << 1;
    }
}

void podstan(char * exp, const char * str, const char * data, const char * vars){
    for(int i=0;i<strlen(str);i++){
        if(isalpha(str[i])){
            exp[i] = data[strchr(vars,tolower(str[i]))-vars];
        }
        else{
            exp[i]=str[i];
        }
    }
}

void print_SDNF(const char *vars, const char **minterms, int minterm_count) {
    if (minterm_count == 0) {
        printf("СДНФ не существует (функция тождественно равна 0)\n");
        return;
    }
    
    printf("СДНФ: ");
    for (int i = 0; i < minterm_count; i++) {
        if (i > 0) printf("+");
        printf("(");
        const char *term = minterms[i];
        int var_count = strlen(term);
        for (int j = 0; j < var_count; j++) {
            if (j > 0) printf("*");
            if (term[j] == '0') {
                printf("!%c", vars[j]);
            } else {
                printf("%c", vars[j]);
            }
        }
        printf(")");
    }
    printf("\n");
}

void print_SKNF(const char *vars, const char **maxterms, int maxterm_count) {
    if (maxterm_count == 0) {
        printf("СКНФ не существует (функция тождественно равна 1)\n");
        return;
    }
    
    printf("СКНФ: ");
    for (int i = 0; i < maxterm_count; i++) {
        if (i > 0) printf("*");
        printf("(");
        const char *term = maxterms[i];
        int var_count = strlen(term);
        for (int j = 0; j < var_count; j++) {
            if (j > 0) printf("+");
            if (term[j] == '1') {
                printf("!%c", vars[j]);
            } else {
                printf("%c", vars[j]);
            }
        }
        printf(")");
    }
    printf("\n");
}

// Проверяет, влияет ли переменная с индексом var_idx на результат функции
// Возвращает 1 если влияет, 0 если переменная фиктивная (не влияет)
int is_var_dummy(int var_idx, const char *str, const char *vars, int num_vars) {
    int num_rows = pow(2, num_vars);
    char *data = calloc(num_vars + 1, 1);
    char *exp = calloc(strlen(str) + 1, 1);
    
    for (int i = 0; i < num_rows; i++) {
        bin(data, i, num_vars);
        
        // Сохраняем оригинальное значение переменной
        char original_val = data[var_idx];
        
        // Вычисляем с переменной = '0'
        data[var_idx] = '0';
        podstan(exp, str, data, vars);
        int start = 0;
        int result0 = value(&start, exp, 0);
        
        // Вычисляем с переменной = '1'
        data[var_idx] = '1';
        podstan(exp, str, data, vars);
        start = 0;
        int result1 = value(&start, exp, 0);
        
        // Восстанавливаем значение
        data[var_idx] = original_val;
        
        // Если результаты разные хотя бы для одного набора — переменная влияет
        if (result0 != result1) {
            free(data);
            free(exp);
            return 0; // не фиктивная
        }
    }
    
    free(data);
    free(exp);
    return 1; // фиктивная
}

void print_dummy_vars(const char *vars, const char *str, int num_vars) {
    int dummy_count = 0;
    char *dummy_vars = calloc(num_vars + 1, 1);
    
    for (int i = 0; i < num_vars; i++) {
        if (is_var_dummy(i, str, vars, num_vars)) {
            dummy_vars[dummy_count] = vars[i];
            dummy_count++;
        }
    }
    
    if (dummy_count == 0) {
        printf("Фиктивных переменных нет\n");
    } else {
        printf("Фиктивные переменные: ");
        for (int i = 0; i < dummy_count; i++) {
            if (i > 0) printf(", ");
            printf("%c", dummy_vars[i]);
        }
        printf("\n");
    }
    
    free(dummy_vars);
}

int main(){
    int j = 0;
    char *str = calloc(201, 1);
    if (!str) {
        return 1;
    }

    printf("Enter filename: ");
    if (scanf("%199s", str) != 1) {
        free(str);
        return 1;
    }

    FILE *file = fopen(str, "r");
    if (!file) {
        perror("fopen");
        free(str);
        return 1;
    }

    if (fgets(str, 201, file) == NULL) {
        printf("File is empty or read error.\n");
        fclose(file);
        free(str);
        return 0;
    }

    str[strcspn(str, "\r\n")] = '\0';

    printf("\n%s\n", str);
    
    printf("\n%s\n",str);
    char *vars = calloc(strlen(str) + 1, 1);
    for(int i = 0; i<strlen(str);i++){
        char c = str[i];
        if(isalpha(c)){
            char low = tolower(c);
            if (strchr(vars,low)==NULL){
                vars[j]=low;
                j++;

            };
        }
    }
   
    char *data = calloc(strlen(str)+1,1);
    char * exp = calloc(strlen(str)+1,1);
    
    int num_vars = strlen(vars);
    int num_rows = pow(2, num_vars);
    
    // Массивы для хранения minterms и maxterms
    char **minterms = calloc(num_rows, sizeof(char*));
    char **maxterms = calloc(num_rows, sizeof(char*));
    int minterm_count = 0;
    int maxterm_count = 0;
    
    for(int i = 0;i<num_rows;i++){
        bin(data,i,num_vars);
        podstan(exp, str, data, vars);
        int start = 0;
        int result = value(&start,exp,0);
        printf("%s %i\n", data, result);
        
        if (result) {
            minterms[minterm_count] = calloc(num_vars + 1, 1);
            strcpy(minterms[minterm_count], data);
            minterm_count++;
        } else {
            maxterms[maxterm_count] = calloc(num_vars + 1, 1);
            strcpy(maxterms[maxterm_count], data);
            maxterm_count++;
        }
    }
    
    // Печать СДНФ и СКНФ
    printf("\n--- СДНФ и СКНФ ---\n");
    print_SDNF(vars, minterms, minterm_count);
    print_SKNF(vars, maxterms, maxterm_count);
    
    // Печать фиктивных переменных
    printf("\n--- Фиктивные переменные ---\n");
    print_dummy_vars(vars, str, num_vars);
    
    // Освобождаем память
    for (int i = 0; i < minterm_count; i++) free(minterms[i]);
    for (int i = 0; i < maxterm_count; i++) free(maxterms[i]);
    free(minterms);
    free(maxterms);
    
    fclose(file);
    free(str);
    free(vars);
    free(data);
    free(exp);
    return 0;
}
